"""Check the SHA-256 digest of every file listed in this distribution."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re


base = Path(__file__).resolve().parent
manifest = base / "SHA256SUMS"
names = set()
for line in manifest.read_text("ascii").splitlines():
    valid = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
    if not valid:
        raise SystemExit("Malformed checksum record")
    expected, name = valid.groups()
    path = base / PurePosixPath(name)
    if (name in names or name == manifest.name or not path.is_file() or
            not path.resolve().is_relative_to(base) or
            path.resolve().relative_to(base).as_posix() != name):
        raise SystemExit(f"Duplicate, invalid or missing file {name}")
    names.add(name)
    if sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Checksum mismatch in {name}")
if not {"paper/main.pdf", "paper/main.tex", "formal/lean/D164Final.lean",
        "formal/replay.py", "verify.py"}.issubset(names):
    raise SystemExit("Missing core distribution entries")
print(f"OK  {len(names)} listed files match SHA256SUMS.")
