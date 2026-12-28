"""Offline replay of the degree-164 theorem and its integer tables."""
import argparse
import ctypes
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent
GOAL = "D164Final"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MEMORY_MIB = 960
MODULE_SECONDS, CHECKER_SECONDS = 120, 300
WINDOWS = os.name == "nt"
FLAGS = subprocess.CREATE_NO_WINDOW | subprocess.IDLE_PRIORITY_CLASS if WINDOWS else 0
PROHIBITED = re.compile(
    r"\b(sorryAx|sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|"
    r"run_tac|run_cmd|partial_fixpoint)\b|^\s*partial\s+def\b", re.M)
DIAGNOSTIC = re.compile(r"error:|warning:|sorryAx", re.I)
REPORT = re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])")
EXPECTED = {
    "#reduce D": "164",
    "#reduce W": "126",
    "#reduce U": "137",
    "#check standard": """ReturnFocus.D164Final.standard {n : Nat} (lo : 4 * 3 ^ 7 + 3 ≤ n)
        (hi : n < 4 * 3 ^ 20 + 3) : Target.Realizable n 153""",
    "#check short": """ReturnFocus.D164Final.short {n : Nat} (lo : 4 * 3 ^ 20 + 3 ≤ n)
        (hi : n < 4 * 3 ^ 186 + 3) : Target.Realizable n 164""",
    "#check middle": """ReturnFocus.D164Final.middle {n : Nat} (lo : 4 * 3 ^ 186 + 3 ≤ n)
        (hi : n < 4 * 3 ^ 510 + 3) : Target.Realizable n 145""",
    "#check upper": """ReturnFocus.D164Final.upper {n : Nat} (lo : 4 * 3 ^ 510 + 3 ≤ n) :
        Target.Realizable n 145""",
    "#check realizable": "ReturnFocus.D164Final.realizable (n : Nat) : 1 ≤ n → Target.Realizable n 164",
    "#check explicit_bound": """ReturnFocus.D164Final.explicit_bound :
        ∃ d, d = 164 ∧ 1 ≤ d ∧ d < 182 ∧ ∀ (n : Nat), 1 ≤ n → Target.Realizable n d""",
    "#check expanded": """
        ReturnFocus.D164Final.expanded (n : Nat) :
        1 ≤ n →
        ∃ f,
          (((∀ (x y : Fin n → Bool), f x = f y → x = y) ∧ ∀ (y : Fin n → Bool), ∃ x, f x = y) ∧
            ∃ x₀, ∀ (y : Fin n → Bool), ∃ k, ClockCycle.run f k x₀ = y) ∧
          ∀ (i : Fin n),
            (List.filter (fun j => decide (∃ x, f (fun u => if u = j then !x u else x u) i ≠ f x i))
              (List.finRange n)).length ≤ 164""",
}


def require(condition, what):
    if not condition:
        raise RuntimeError(what)


def digest(data):
    return sha256(data).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat()


def write(path, data):
    with path.open("xb") as file:
        file.write(data)


def save(path, obj):
    write(path, (json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode())


def read_inputs():
    manifest = (BASE / "inputs.sha256").read_bytes()
    sources = {}
    files = set()
    for line in manifest.decode("ascii").splitlines():
        pin, name = line.split("  ", 1)
        path = BASE / name
        require(path.resolve(strict=True).relative_to(BASE).as_posix() == name and name not in files,
                f"Invalid or duplicate input {name}")
        files.add(name)
        data = path.read_bytes()
        require(pin == digest(data), f"SHA-256 mismatch in {name}")
        if name.startswith("lean/"):
            require(re.fullmatch(r"lean/[A-Za-z][A-Za-z0-9_]*\.lean", name), name)
            require(not PROHIBITED.search(data.decode("utf-8-sig")), f"Prohibited term in {name}")
            sources[path.stem] = data
    required = {"lean-toolchain", "replay.py"}
    for directory in ("lean", "arithmetic"):
        required.update(f"{directory}/{p.name}" for p in (BASE / directory).iterdir()
                        if p.name != "__pycache__")
    require(files == required and len(files) == 230, "Unexpected input list")
    require((BASE / "lean-toolchain").read_bytes() == b"leanprover/lean4:v4.36.0\n", "Wrong toolchain")
    require(len(sources) == 220 and GOAL in sources, "Incomplete Lean sources")
    return digest(manifest), sources


def build_order(sources):
    """All local imports must belong to the closure of GOAL."""
    visited, done, order = set(), set(), []

    def visit(name):
        if name in done or name.split(".")[0] in ("Init", "Lean", "Std"):
            return
        require(name in sources and name not in visited, f"Missing or cyclic import {name}")
        visited.add(name)
        for line in sources[name].decode("utf-8-sig").splitlines():
            if re.match(r"^\s*import\b", line):
                match = re.fullmatch(r"\s*import\s+([A-Za-z0-9_.]+)\s*", line)
                require(match, f"Unsupported import in {name}")
                visit(match[1])
        order.append(name)
        done.add(name)

    visit(GOAL)
    require(done == sources.keys(), f"Unreachable modules {sources.keys() - done}")
    return order


def run(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, timeout=MODULE_SECONDS,
                       creationflags=FLAGS)
    out = p.stdout.decode("utf-8").replace("\r\n", "\n")
    require(p.returncode == 0 and not p.stderr and not DIAGNOSTIC.search(out),
            f"{cmd} exited {p.returncode}\n{out[-4000:]}\n{p.stderr.decode('utf-8', 'replace')}")
    return out


def toolchain(directory, env):
    """Resolve an elan proxy in BASE once. Monitor the actual checker process."""
    ext = ".exe" if WINDOWS else ""
    if directory is None:
        lean = shutil.which("lean")
        require(lean, "Install Lean 4.36.0 or use --bin")
        prefix = run([lean, "--print-prefix"], BASE, env).strip()
        directory = Path(prefix) / "bin"
    lean = (directory / ("lean" + ext)).resolve(strict=True)
    checker = (directory / ("leanchecker" + ext)).resolve(strict=True)
    version = run([lean, "--version"], BASE, env).strip()
    require("version 4.36.0," in version and COMMIT in version, f"Incorrect Lean build {version}")
    return lean, checker, version


def check_messages(name, source, text):
    """Require a single successful Lean diagnostic for every query at its source line."""
    queries = {i: line for i, line in enumerate(source.decode("utf-8-sig").splitlines(), 1)
               if line.startswith(("#check ", "#print axioms ", "#reduce "))}
    messages, uses, answers = {}, set(), []
    checks = reports = 0
    for row in text.splitlines():
        item = json.loads(row)
        pos, data = item["pos"], item["data"].strip()
        i = pos["line"]
        require(item["severity"] == "information" and pos["column"] == 0 and data
                and Path(item["fileName"]).name == name + ".lean" and i in queries
                and i not in messages and not DIAGNOSTIC.search(data), f"{name} unexpected message {row}")
        query = queries[i]
        messages[i] = data
        if query.startswith("#print axioms "):
            result = REPORT.fullmatch(data)
            require(result, f"Unrecognized report in {name} line {i}  {data}")
            axioms = {a.strip() for a in result[2].split(",")} if result[2] else set()
            require(axioms <= ALLOWED, f"{name} line {i}  {data}")
            uses.update(axioms)
            reports += 1
            if name == GOAL:
                key = query.split()[-1]
                if key in {"value", "strict", "maximum", "realizable", "expanded", "explicit_bound"}:
                    require(result[1] == "ReturnFocus.D164Final." + key, data)
                    expected = set() if key in {"value", "strict", "maximum"} else ALLOWED
                    require(axioms == expected, data)
        elif query.startswith("#check "):
            require(":" in data, f"Missing type for {query} in {name}")
            checks += 1
        if name == GOAL and query in EXPECTED:
            require(data.split() == EXPECTED[query].split(), f"Unexpected {query}\n{data}")
            answers.append(query)
    require(messages.keys() == queries.keys(), f"{name} missing lines {queries.keys() - messages.keys()}")
    require(checks == source.count(b"#check ") and reports == source.count(b"#print axioms") > 0,
            f"{name} query counts")
    if name == GOAL:
        require(sorted(answers) == sorted(EXPECTED), "Missing final statements")
    return checks, reports, uses, "".join(messages[i] + "\n" for i in sorted(messages))


def memory_reader():
    """Sample the peak working set or resident size of the checker itself."""
    if WINDOWS:
        class Counters(ctypes.Structure):
            _fields_ = [("cb", ctypes.c_uint32), ("faults", ctypes.c_uint32),
                        ("peak", ctypes.c_size_t), ("rest", ctypes.c_size_t * 7)]
        info = Counters()
        info.cb = ctypes.sizeof(info)
        query = ctypes.WinDLL("psapi", use_last_error=True).GetProcessMemoryInfo
        query.argtypes = [ctypes.c_void_p, ctypes.POINTER(Counters), ctypes.c_uint32]

        def sample(p):
            if not query(int(p._handle), ctypes.byref(info), info.cb):
                raise ctypes.WinError(ctypes.get_last_error())
            return info.peak
    elif sys.platform.startswith("linux"):
        def sample(p):
            status = Path(f"/proc/{p.pid}/status").read_bytes()
            match = re.search(rb"(?m)^VmHWM:\s+(\d+)\s+kB", status)
            if not match:
                raise OSError("Cannot read VmHWM")
            return int(match[1]) * 1024
    elif sys.platform == "darwin":
        # PROC_PIDTASKINFO starts with the virtual and resident sizes in bytes.
        query = ctypes.CDLL("/usr/lib/libproc.dylib").proc_pidinfo
        query.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_int]
        buf = (ctypes.c_uint64 * 128)()

        def sample(p):
            if query(p.pid, 4, 0, buf, ctypes.sizeof(buf)) < 16:
                raise OSError("Cannot read PROC_PIDTASKINFO")
            return buf[1]
    else:
        raise SystemExit("Checker memory monitoring needs Windows, Linux with /proc, or macOS")
    return sample


def kernel(checker, dest, env, sample):
    command = [checker, "--fresh", "--verbose", GOAL]
    start = time.monotonic()
    peak = 0
    log = dest / "kernel.log"
    with log.open("xb") as stream, subprocess.Popen(
            command, cwd=dest, env=env, creationflags=FLAGS,
            stdout=stream, stderr=subprocess.STDOUT) as p:
        def finished():
            nonlocal peak
            if WINDOWS:
                return p.poll() is not None
            pid, status, usage = os.wait4(p.pid, os.WNOHANG)
            if pid:
                p.returncode = os.waitstatus_to_exitcode(status)
                peak = max(peak, usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024))
            return bool(pid)

        try:
            while not finished():
                try:
                    peak = max(peak, sample(p))
                except OSError:
                    # A process can finish between the status and memory calls.
                    if finished():
                        break
                    raise
                require(peak <= MEMORY_MIB * 1024**2, f"Checker exceeded {MEMORY_MIB} MiB")
                require(time.monotonic() - start <= CHECKER_SECONDS, "Checker timeout")
                time.sleep(0.05)
        finally:
            if p.poll() is None:
                p.kill()
            p.wait()
    elapsed = time.monotonic() - start
    text = log.read_text(encoding="utf-8").strip()
    require(elapsed <= CHECKER_SECONDS and 0 < peak <= MEMORY_MIB * 1024**2,
            f"Checker resource limits  seconds={elapsed:.3f}  peak={peak}")
    require(p.returncode == 0 and text == f"replaying {GOAL} with --fresh",
            f"Checker exited {p.returncode}\n{text[-4000:]}")
    return dict(exit=p.returncode, seconds=round(elapsed, 3), peak_bytes=peak,
                command=[checker.name, *command[1:]], exe_sha256=digest(checker.read_bytes()))


def replay(dest, args):
    start = now()
    pin, sources = read_inputs()
    order = build_order(sources)
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
    env.update(LEAN_NUM_THREADS="1", LEAN_PATH=str(dest / "obj"))
    print(f"Checked inputs {pin}", flush=True)
    arithmetic = run([sys.executable, "-IB", "-X", "utf8", BASE / "arithmetic/check.py"], dest, env)
    require(arithmetic.encode() == (BASE / "arithmetic/arithmetic.txt").read_bytes(),
            "Missing or inconsistent arithmetic results")
    write(dest / "arithmetic.log", arithmetic.encode())
    print(arithmetic, end="", flush=True)
    require(read_inputs() == (pin, sources), "Inputs changed during arithmetic")
    if args.arithmetic_only:
        return
    sample = memory_reader()
    lean, checker, version = toolchain(args.bin, env)
    print(version, flush=True)
    obj = dest / "obj"
    obj.mkdir()
    for m in order:
        write(dest / (m + ".lean"), sources[m])
    built, uses = {}, set()

    def unchanged():
        require(read_inputs() == (pin, sources), "Inputs changed")
        for mod, data in sources.items():
            require((dest / (mod + ".lean")).read_bytes() == data, f"Source changed {mod}")
            require(digest((obj / (mod + ".olean")).read_bytes()) == built[mod]["object_sha256"],
                    f"Object changed {mod}")

    options = ["--json", "-j1", f"-M{MEMORY_MIB}", "-DElab.async=false", "-R", "."]
    with (dest / "build.log").open("x", encoding="utf8", newline="\n") as log:
        for i, name in enumerate(order, 1):
            code = sources[name]
            began = time.monotonic()
            print(f"[{i:3}/{len(order)}] {name}", flush=True)
            cmd = [lean, *options, "-o", f"obj/{name}.olean", name + ".lean"]
            output = run(cmd, dest, env)
            print(json.dumps([lean.name, *cmd[1:]]), output, sep="\n", file=log, flush=True)
            checks, reports, axioms, summary = check_messages(name, code, output)
            uses.update(axioms)
            require((dest / (name + ".lean")).read_bytes() == code, f"Source changed {name}")
            built[name] = dict(sha256=digest(code), checks=checks, reports=reports,
                               object_sha256=digest((obj / (name + ".olean")).read_bytes()),
                               seconds=round(time.monotonic() - began, 3), exit=0)
            if name == GOAL:
                write(dest / "goal.txt", summary.encode())
                print(summary[summary.index("ReturnFocus.D164Final.realizable (n"):], end="", flush=True)
    build_end = now()
    checks = sum(row["checks"] for row in built.values())
    reports = sum(row["reports"] for row in built.values())
    require((len(built), checks, reports) == (220, 1037, 2152), "Wrong totals")
    save(dest / "built.json", built)
    unchanged()
    print(f"Checking all imports with leanchecker --fresh --verbose {GOAL}", flush=True)
    result = kernel(checker, dest, env, sample)
    unchanged()
    logs = ["arithmetic.log", "build.log", "goal.txt", "built.json", "kernel.log"]
    evidence = dict(start=start, build_end=build_end, end=now(), manifest_sha256=pin,
                    goal=GOAL, modules=len(built), checks=checks, axiom_queries=reports,
                    axioms=sorted(uses), warnings=0, all_exit=0, checker=result, version=version,
                    lean_sha256=digest(lean.read_bytes()), python=sys.version.split()[0],
                    hashes={f: digest((dest / f).read_bytes()) for f in logs})
    save(dest / "evidence.json", evidence)
    print(json.dumps(evidence, sort_keys=True, indent=2))
    print("PASS  220 modules, 1037 type queries, 2152 axiom reports, fresh kernel replay.")


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later without -O")
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="keep the build and logs in a new directory")
    parser.add_argument("--bin", type=Path, help="use this Lean toolchain's bin directory")
    parser.add_argument("--arithmetic-only", action="store_true", help="skip all Lean invocations")
    args = parser.parse_args()
    if args.out:
        dest = args.out.resolve()
        require(not dest.is_relative_to(BASE), "Choose a new output directory outside formal")
        dest.mkdir()
        replay(dest, args)
    else:
        with tempfile.TemporaryDirectory(prefix="degree164-") as tmp:
            replay(Path(tmp).resolve(), args)


if __name__ == "__main__":
    main()
