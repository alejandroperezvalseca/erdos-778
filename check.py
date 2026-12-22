"""Check the list of declarations and the axioms reported by Lean.

From the project directory, run 'python3 check.py' after 'lake build'.
Supply a text file to inspect a previously captured report without running Lean.
"""
from pathlib import Path
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COUNT = 33


def check(source, report):
    declarations = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    statements = re.findall(r"^#check ([\w.]+)$", source, re.M)
    if len(set(declarations)) != COUNT or sorted(declarations) != sorted(statements):
        raise ValueError("Check.lean must list all declarations exactly once")
    if len(declarations) != COUNT:
        raise ValueError("duplicate declarations in Check.lean")
    if re.search(r"\b(?:error|warning):|sorryAx|\bsorry\b|Lean\.ofReduceBool", report):
        raise ValueError("unexpected diagnostic or assumption")
    found = re.findall(r"^'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]\s*$", report, re.M)
    if [name for name, _ in found] != declarations:
        raise ValueError("incomplete or unexpected list of axiom reports")
    for name, raw in found:
        axioms = [a.strip() for a in raw.split(",")]
        if len(axioms) != len(ALLOWED) or set(axioms) != ALLOWED:
            raise ValueError(f"unrecognized axiom list for {name}: {raw}")
    return len(found)


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 check.py [report.txt]")
    folder = Path(__file__).resolve().parent
    if len(sys.argv) == 1:
        output = subprocess.run(
            ["lake", "env", "lean", "-j1", "Check.lean"], cwd=folder, check=True,
            stdout=subprocess.PIPE, encoding="utf-8"
        ).stdout
    else:
        output = Path(sys.argv[1]).read_text(encoding="utf-8")
    n = check((folder / "Check.lean").read_text(encoding="utf-8"), output)
    print(f"{n} declarations checked. Each reports propext, Classical.choice and Quot.sound.")


if __name__ == "__main__":
    main()
