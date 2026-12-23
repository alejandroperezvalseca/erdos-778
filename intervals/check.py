"""Verify the entry points and axioms in the Lean report for Star.Sharp.

Run python3 check.py after building. With a saved report as its argument,
the checker only inspects that file. It does not rerun Lean in that mode.
"""
from pathlib import Path
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = """
Erdos778.star_add_one
Erdos778.star_add_two
Erdos778.star_add_three
Star.Gap.classify
Star.Gap.covers_atlas
Star.Gap.strong
Star.Gap.transfer
Erdos778.star_add_three_of_mod_four_eq_three
Erdos778.star_add_three_all
Erdos778.star_separation
Erdos778.star_interval_unique
Erdos778.star_four_consecutive
Star.Gap.raise_strategy
Erdos778.star_strong_iff
Star.Gap.tiny
Star.Gap.six
Erdos778.star_separation_from_three
Erdos778.star_interval_lower
Erdos778.star_four_consecutive_iff
""".split()


def check(source, report):
    for directive in ["#print axioms", "#check"]:
        names = re.findall(rf"^{directive} ([\w.]+)$", source, re.M)
        if names != NAMES:
            raise ValueError(f"{directive} list does not match the entry points")
    if re.search(r"\b(?:error|warning):|sorryAx|\bsorry\b|Lean\.ofReduceBool", report):
        raise ValueError("unexpected diagnostic or assumption")
    found = re.findall(r"^'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]\s*$", report, re.M)
    if [name for name, _ in found] != NAMES:
        raise ValueError("incomplete or unexpected list of axiom reports")
    for name, raw in found:
        if not re.search(rf"^{re.escape(name)}(?=\s|:)", report, re.M):
            raise ValueError(f"missing statement for {name}")
        axioms = [a.strip() for a in raw.split(",")]
        if len(axioms) != len(ALLOWED) or set(axioms) != ALLOWED:
            raise ValueError(f"unrecognized axiom list for {name}: {raw}")
    return len(found)


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 check.py [report.txt]")
    folder = Path(__file__).resolve().parent
    if len(sys.argv) == 1:
        proc = subprocess.run(
            ["lake", "env", "lean", "-j1", "CheckInterval.lean"], cwd=folder,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8"
        )
        if proc.returncode:
            sys.stderr.write(proc.stdout)
            raise SystemExit(proc.returncode)
        output = proc.stdout
    else:
        output = Path(sys.argv[1]).read_text(encoding="utf-8")
    n = check((folder / "CheckInterval.lean").read_text(encoding="utf-8"), output)
    print(f"{n} declarations checked. Each reports propext, Classical.choice and Quot.sound.")


if __name__ == "__main__":
    main()
