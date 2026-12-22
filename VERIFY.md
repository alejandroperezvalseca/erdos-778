# Verification record

The Lean project was checked on 22 December 2026 on Linux x86-64 using Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`) and Lake 5.0.0-src+5045d00. The mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`.

The project was copied to an empty directory with no prior project build artifacts. The nine external package checkouts and their caches were reused. Each checkout's HEAD matched [the Lake manifest](lake-manifest.json), with no changes to tracked dependency files. The project libraries were built with one Lean thread and the Lake build cache disabled. Only the external packages had prebuilt objects. [The build log](build.txt) records the package revisions, target builds and the initial run of [Check.lean](Check.lean).

After that initial check, the reporting file alone was expanded to print three additional axiom lists and four additional theorem statements. Hashes of all other project files were checked against the original build. The [expanded Lean output](check_output.txt) is the report for the distributed version. It lists 33 declarations. Each depends on `propext`, `Classical.choice` and `Quot.sound`. No listed theorem needs `sorryAx` or an external solver axiom.

## Repeating the verification

From the project directory, after fetching dependencies as described in the [README](README.md), run

```sh
export LEAN_NUM_THREADS=1
lake --no-cache build
lake env lean -j1 Check.lean
```

For a lower-memory build, each target may be requested separately.

```sh
set -e
export LEAN_NUM_THREADS=1
for target in Star Fixed Levels Rows Degree Centers Decisive Prefix Cascade Exponential
do
    lake --no-cache build "$target"
done
lake --no-cache build
python3 check.py
```

[check.py](check.py) runs Lean and compares its report against the list of declarations and the expected axioms. To inspect just the stored report, run `python3 check.py check_output.txt`. That offline inspection does not compile Lean. To check for copies damaged in transit, run `sha256sum -c SHA256SUMS` from the extracted directory before building.

The axiom report covers the named declarations, including their transitive proof dependencies. It cannot certify the informal interpretation of the definitions, nor does it test any finite strategy certificate.
