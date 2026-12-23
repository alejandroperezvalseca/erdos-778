# Verification notes

The entry points are [Star/Interval.lean](Star/Interval.lean) for the residue and separation theorems and [Star/Sharp.lean](Star/Sharp.lean) for the stronger payoff, the small boundary cases and the exact interval statement. The [reporting file](CheckInterval.lean) restates four conclusions before requesting 19 types and their axiom dependencies.

## Correspondence with the game

The declaration text for `boardEdges`, `graphOf`, `FirstWins`, `BiasedFirstWins` and `AliceWinsStar` in [Star/Game.lean](Star/Game.lean) was compared with [Formal Conjectures at revision 103d1743c259b8e7cc83f9100bf7194422c024a5](https://github.com/google-deepmind/formal-conjectures/blob/103d1743c259b8e7cc83f9100bf7194422c024a5/FormalConjectures/ErdosProblems/778.lean). All five definitions, including the recursive turns, the single-edge biases and the strict maximum-degree comparison, match verbatim. This comparison concerns the declarations themselves. Imports and the selection of auxiliary results differ.

## Toolchain and build

The [Lake manifest](lake-manifest.json) pins nine packages including mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The project uses Lean 4.34.1 on Linux x86-64. [The build log](build.txt) records the package revisions, Lean and Lake versions, project builds and the report.

The verification directory started without any build products for the project. The external package checkouts and their caches were reused after verifying that all nine revisions matched the manifest and that no tracked dependency files were modified. The project compiled with the Lake build cache disabled. Only the dependency directory was shared.

After fetching the dependencies as described in the [README](README.md), the following sequence limits memory use by building the eight tables one at a time.

```sh
set -e
export LEAN_NUM_THREADS=1
lake --no-cache build Star.Gap.Atlas
for i in 0 1 2 3 4 5 6 7
do
    lake --no-cache build "Star.Gap.Rows$i"
done
lake --no-cache build
lake env lean -j1 CheckInterval.lean > local-report.txt
python3 check.py local-report.txt
lake env leanchecker -v Star
```

The [axiom report](check_output.txt) is the original output from Lean. Each declaration reports exactly `propext`, `Classical.choice` and `Quot.sound`. This includes the proofs that the tables are complete, the argument for the exceptional residue and both interval statements. The finite computations use `decide +kernel`. There is no native reduction axiom, external game solver or admitted proof in the argument.

[The replay log](replay.txt) records a second pass over the 38 project modules using `leanchecker`. For each module this asks Lean's own kernel to replay its declarations with their imports. This reuses the installed Lean kernel and the imported libraries. The declarations in mathlib are outside this replay.

## Quick checks without compiling

```sh
sha256sum -c SHA256SUMS
python3 check.py check_output.txt
python3 audit_tables.py
```

The first command checks the integrity of the supplied files. The second runs the report parser on the saved output. Running `python3 check.py` without a file instead invokes Lean, so the project must already be built.

[The optional Python reader](audit_tables.py) reads the template and strategy data directly from the Lean source files using only the standard library. It reconstructs the free graphs, both turns, the 64 lists of inverse moves and every identification. It enumerates the 14,475 transversals of the 967 exclusion strategies and evaluates the red degree offsets directly. It also checks the 416 final choices on six vertices by comparing the maximum degrees of the two colors. The proof of the induction over arbitrary boards, the reduction of columns and the transfers to the original game are in Lean. The Python script checks just the finite data.

These checks address mathematical correctness under the given definitions. They do not establish priority, replace a review of the problem statement or decide the winner at every order.
