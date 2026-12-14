"""Small, sequential checks. No project build, no network, no persistent oleans."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
SRC = BASE / "lean"
FORMAL = BASE
MODULES = ["Wiring", "Hierarchy", "ClockCycle", "Ring", "Rom", "Guard", "Bridge", "Locality", "Alphabet", "Borrow", "Carry", "Sweep", "Suffix", "Prefix", "Formula", "Leaf", "LeafHW", "Assembler", "Reduction", "CarryLeaf", "BeforeAfter", "PhysicalRing", "ClassGate", "Invariant", "Route", "SeedRing", "SeedLower", "MaskGate", "Phase", "PrefixMachine", "Decoder", "Dispatch", "PortControl", "FormulaMachine", "SuffixMachine", "MoveHeavy", "PortGate", "RomIndex", "RomHW", "FixedHeavy", "Light", "ShearGate", "ShearRoute", "Synthesis", "SeedIndex", "Test", "ScanKit", "BinaryScan", "Field", "PinnedLeaf", "AlignedRoute", "PaddedLeaf", "SeedLeaf", "SeedV", "ShearIndex", "ShearBase", "GuardScan", "AlignedScan", "PinScan", "FanIndex", "Pitch", "Target", "WordScan", "Join", "Plain", "ShearSelect", "ShearAddress", "ShearScan", "Regions", "SpareScan", "TripleScan", "QuadScan", "SeedVis", "AllDimensions"]
IMPORTS = set(MODULES)
assert (FORMAL / "lean-toolchain").is_file()
assert len(sys.argv) == 1
sys.stdout.reconfigure(encoding="utf-8")

def invoke(args, tmp):
    opts = {}
    if os.name == "nt":
        opts["creationflags"] = subprocess.IDLE_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
    p = subprocess.run(["lean", *args], cwd=FORMAL, capture_output=True, timeout=120,
                       env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=tmp), **opts)
    text = (p.stdout + p.stderr).decode("utf-8").replace("\r\n", "\n").strip()
    text = text.replace(str(SRC) + os.sep, "")
    if p.returncode or "warning:" in text or "sorryAx" in text or "error:" in text:
        raise RuntimeError(text or "Lean did not exit cleanly")
    return text

def replay():
    assert len(set(MODULES)) == len(MODULES)
    assert set(MODULES) == {p.stem for p in SRC.glob('*.lean')}
    logs = {}
    with TemporaryDirectory(prefix="return-lean-") as tmp:
        version = invoke(["--version"], tmp)
        print(version)
        assert "version 4.36.0" in version, version
        print("Each module: -j1 -M960 -DElab.async=false, 120 s limit, one process at a time")
        for name in MODULES:
            path = SRC / (name + ".lean")
            code = path.read_bytes()
            if re.search(rb"(?m)^\s*(?:axiom|unsafe|partial def)\b|\b(?:sorry|admit|native_decide)\b", code):
                raise RuntimeError(f"prohibited declaration or placeholder in {name}")
            digest = hashlib.sha256(code).hexdigest()
            args = ["-j1", "-M960", "-DElab.async=false", "-R", str(SRC)]
            if name in IMPORTS:
                args += ["-o", str(Path(tmp) / (name + ".olean"))]
            result = invoke([*args, str(path)], tmp)
            if path.read_bytes() != code:
                raise RuntimeError(f"source changed during replay: {name}")
            reports = re.findall(r"depends on axioms: \[([^]]*)\]", result)
            count = len(reports) + result.count("does not depend on any axioms")
            if count == 0 or count != code.count(b"#print axioms"):
                raise RuntimeError(f"no axiom report in {name}")
            for report in reports:
                if not set(map(str.strip, report.split(","))) <= {
                    "propext", "Classical.choice", "Quot.sound"
                }:
                    raise RuntimeError(report)
            logs[name] = result + "\n"
            print(f"OK {name}.lean {digest}  #print axioms: {count}", flush=True)
    print("All reported dependencies within propext, Classical.choice, Quot.sound.")
    print("AllDimensions.exact_cycle is unconditional. Boolean states; not a claim about external review.")
    print(logs["AllDimensions"], end="")

if __name__ == "__main__":
    replay()
