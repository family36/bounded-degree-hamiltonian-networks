"""Rebuild the manuscript in a new directory with Python 3.10+ and TeX Live."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys


PAPER = Path(__file__).resolve().parent
PROBLEM = re.compile(
    r"^!|Overfull \\[hv]box|^Missing character|undefined (?:references|citations)|"
    r"multiply defined|Rerun to get|^LaTeX Warning: (?:Reference|Citation|Label)|"
    r"^Package (?:hyperref|bookmark) Warning:|^pdfTeX warning|^LaTeX Font Warning",
    re.IGNORECASE | re.MULTILINE,
)


def run(dest, name, args):
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=dest)
    (dest / (name + ".txt")).write_bytes(result.stdout)
    if result.returncode:
        output = result.stdout.decode("utf-8", errors="replace")
        raise SystemExit(f"{name} exited {result.returncode}\n{output[-2500:]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory, outside paper/")
    dest = parser.parse_args().directory.resolve()
    if dest.is_relative_to(PAPER) or dest.exists():
        raise SystemExit("Choose an unused directory outside paper/.")
    dest.mkdir()
    for src in sorted(PAPER.rglob("*")):
        if src.is_file() and src.suffix in {".tex", ".bib"}:
            copy = dest / src.relative_to(PAPER)
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, copy)

    engine = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
              "-file-line-error", "-halt-on-error", "-recorder", "main.tex"]
    run(dest, "pass1", engine)
    run(dest, "bibtex", ["bibtex", "main"])
    blg = (dest / "main.blg").read_text("utf-8", errors="replace")
    if "Warning--" in blg or "error message" in blg:
        raise SystemExit("Check main.blg for BibTeX diagnostics.")
    for iteration in range(2, 7):
        old = (dest / "main.aux").read_bytes()
        run(dest, f"pass{iteration}", engine)
        if iteration >= 3 and old == (dest / "main.aux").read_bytes():
            break
    else:
        raise SystemExit("Labels still changing after six passes.")
    log = (dest / "main.log").read_text("utf-8", errors="replace")
    issues = [line for line in log.splitlines() if PROBLEM.search(line)]
    if issues:
        raise SystemExit("Check main.log\n" + "\n".join(issues))
    pdf = dest / "main.pdf"
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    print(f"Built {pdf} with {iteration} pdfLaTeX passes and BibTeX")
    print(f"SHA-256 {digest}")
    if (PAPER / "main.pdf").is_file():
        same = digest == hashlib.sha256((PAPER / "main.pdf").read_bytes()).hexdigest()
        print("Byte match with supplied PDF" if same else
              "Bytes differ from the supplied PDF. Compare TeX versions and rendered pages.")


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later.")
    main()
