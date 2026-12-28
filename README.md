# Lean proofs for the star game in Erdős problem 778(iii)

Alice and Bob alternately claim one unclaimed edge of $K_n$, Alice first. Once all edges are claimed, Alice wins exactly when her maximum degree is **strictly** larger than Bob's. A tie is a win for Bob. See [Erdős 778](https://www.erdosproblems.com/778) and [the Lean game definition](Star/Game.lean).

## Every interval of four consecutive orders

**Bob wins at least three of the four games of orders $j,j+1,j+2,j+3$ for every $j\ge 3$.** The starting point is sharp, since Alice wins at both 2 and 3. More generally, Bob wins at least $\lfloor 3L/4\rfloor$ of the orders in $[j,j+L)$ for every $j\ge 3$ and every nonnegative integer $L$. Whether Bob wins for every $n\ge 4$ remains open in this work.

The key step rules out Alice wins at both $m$ and $m+3$ when $m\ge 7$ and $m\equiv 3\pmod 4$. This extends the distance-three conclusion of [AfwAllah's proof](https://github.com/srfahd/erdos-778/blob/8ac2617069a4521ec25b9758167e47300a26943b/degree.md). It strengthens the conclusion for individual intervals while leaving the known lower density bound of $3/4$ unchanged.

* [Read the proof and run the standalone Lean project](intervals/README.md).
* [The missing residue and separation](intervals/Star/Interval.lean) and [the sharp endpoint, arbitrary lengths and stronger winning condition](intervals/Star/Sharp.lean) give the main Lean statements.
* [Verification notes](intervals/VERIFY.md) cover the 38 project modules, the axiom report and the finite strategy tables. Run the new project's commands from the **`intervals/`** directory.

## Earlier project at the repository root

The [original version](https://github.com/alejandroperezvalseca/erdos-778/tree/7f72967eba89fba039ae610eab354eebc84e34c8) covers the blocks $4k,4k+1,4k+2,4k+3$ for $k\ge 1$, the lower density bound of $3/4$ and several related results. The rest of this page describes that project. Its commands run from the repository root.

## Reproduce the checks

Use Lean and Lake through elan. The project pins Lean 4.34.1 in [lean-toolchain](lean-toolchain) and all nine dependency revisions in [lake-manifest.json](lake-manifest.json). From the extracted project directory, run the following in a POSIX shell. Git and a network connection are required for an initial dependency download.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean */*.lean | sort -u)
lake build
lake env lean -j1 Check.lean
```

The cache step downloads compiled dependencies to save time. It can be omitted if the dependencies are already built. The one-thread setting reduces peak memory. To check just the density argument, use `lake build Star` and inspect [Star.lean](Star.lean). [Check.lean](Check.lean) imports the full project. [Verification notes](VERIFY.md) include the scope of the build, the recorded output and how to repeat the checks. No external game solver or strategy file is required.

## Why the block argument works

Write $d_i$ for Alice's final degree. Bob's degree at $i$ is $n-1-d_i$, so Bob wins precisely when $\max_i d_i+\min_i d_i\le n-1$.

Suppose Alice wins at $m\ge3$. By [Malekshahian and Spiro, section 3, Propositions 9 and 10](https://arxiv.org/abs/2410.18304), Bob wins at $m+1$ and $m+2$. Both implications are included here. The third step in [Star.lean](Star.lean) applies when $m\not\equiv3\pmod4$. We give the argument for $m=4k$, which suffices for the block theorem.

1. **Bob plays first on $K_m$.** By using Alice's strategy with colors reversed he can attain maximum degree $D$ strictly larger than his opponent's $R$. He also gets $D\ge m/2+1$. Otherwise $R\le m/2-1$ would give every blue vertex degree at least $m/2$. This contradicts the average blue degree $(m-1)/2$, since $K_m$ has an even number of edges.
2. **Add a marked move.** Play Alice first on $K_{m+1}$ with one extra cell at $a$. Taking that cell contributes one point to Alice at $a$ if she takes it and zero otherwise. Remove an endpoint $u$ of Alice's opening, choosing $a$ whenever the opening involves $a$, including the extra cell. Bob can now play first on the untouched $K_m$. There are $m$ other cells still free. If $a\ne u$, pair the extra cell with $ua$. Pair the rest arbitrarily and answer inside each pair. Bob plays first on the inner board. If Alice exhausts it, Bob opens any remaining pair and keeps taking mates when available. Alice still gets at most one cell per pair. Each inner vertex gets at most one exterior red point. Alice's largest score is at most $\max(R+1,1+m/2)\le D$, and at a vertex of blue degree $D$ inside she scores at most $m-D$. The sum of her extreme scores is at most $m$.
3. **Remove two vertices.** On $K_{m+3}$ answer Alice's first edge $ub$ with $uv$ for a fresh $v$. Use the marked game on the remaining $m+1$ vertices with $vb$ as the cell at $b$. For each of the $m$ other inner vertices $x$, pair $ux$ with $vx$. Each inner degree of Alice is at most its marked score plus one. The two extreme inner degrees therefore sum to at most $m+2$. Also $d_u+d_v\le m+2$ by counting the $m$ pairs and the two edges to $b$. Whichever group contains a maximum, some degree compensates it. If the marked game ends with Bob to move, he takes any available edge and thereafter takes the mate of Alice's last move whenever available. This still prevents Alice from taking an entire pair.

A pair of Alice wins in one block would have gap one, two or three. Only the gap of three requires the third step, and then the smaller order is $4k$. Counting disjoint blocks yields the lower density bound. In Lean, `star_count` proves $3N\le 4|\{i<N:\neg\mathrm{AliceWinsStar}(i)\}|+20$ for all natural $N$, including small values.

## What the Lean declarations establish

| Entry points | Scope |
|---|---|
| [Star](Star.lean) | `star_add_one` and `star_add_two` for $m\ge3$, `star_add_three` with the residue restriction, `star_block`, `star_count` and `star_density_three_quarters`. The last theorem uses `Set.lowerDensity`. |
| [Fixed](Fixed.lean) | `Fixed.classification` proves `HasPairing n ↔ n = 5` for $n\ge2$. The [table model](Fixed/Table.lean) partitions the edges into pairs with at most one blank and requires the inequality for every transversal. This is a static condition on all signs. |
| [Levels](Levels.lean) | For fixed $t$, the orders where Alice can commit to $k$ with $\Delta_R\ge k>\Delta_B$ while her edges still use at most $2t$ vertices have density zero. The choice of $k$ and the time of announcement can depend on play. See [Early](Levels/Early.lean), [Frequency](Levels/Frequency.lean) and [Connect](Levels/Connect.lean). For $n\ge3$ and $n\le2t$ the condition is equivalent to an ordinary Alice win. |
| [Rows](Rows.lean) | `Rows.max_degree` gives a defense for $n\ge5$ after Alice opens $uv$. While there is still an unclaimed edge disjoint from $\{u,v\}$, she may take at most one further edge touching $u$ or $v$. The restriction ends when that interior board is empty. |
| [Decisive](Decisive.lean) | Conditional on an Alice win, any prescribed edge can be made decisive. A fixed list in which Alice can force a winning center has at least $n-1$ vertices, for $n\ge3$. [Value](Decisive/Value.lean) and [Offsets](Decisive/Offsets.lean) give conditional minimax bounds for perturbed comparisons and deleted edges. |
| [Degree](Degree.lean) | In separate one-sided games, a player can force a signed degree of at least $\sqrt{(n^2-1)/(112n)}$ when moving first on $n\ge3$ vertices or second on $n+2$ vertices. |
| [Centers](Centers.lean), [Prefix](Prefix.lean), [Cascade](Cascade.lean), [Exponential](Exponential.lean) | Finite inequalities and strategy reductions for auxiliary games controlling one side of the degree discrepancy. Exact numerical hypotheses are printed by [Check.lean](Check.lean). |

The [separate interval project](intervals/README.md) extends the block result to every starting order from three onwards. The gap-five result, asymptotic deductions from the auxiliary inequalities and conjectures on optimal openings are outside the scope of these packages.

## Sources and attribution

* [Malekshahian and Spiro](https://arxiv.org/abs/2410.18304) proved a $2/3$ density bound for the star game. Their $3/4$ bound in the same paper concerns the clique game. For a stronger conjecture about regular graphs, see [Cambie and Provoost, Conjecture 7](https://arxiv.org/abs/2505.03497).
* Fahd AfwAllah also published the [star density and fixed-pairing results](https://erdosproblemaday.com/submission/ue68sd). See his [density argument](https://github.com/srfahd/erdos-778/blob/b8587a1004e5ae077e10f528dd10f22f08407d56/degree.md) and [pairing argument](https://github.com/srfahd/erdos-778/blob/b8587a1004e5ae077e10f528dd10f22f08407d56/degreepair.md). His finite results, including [14](https://erdosproblemaday.com/submission/457kf8), [15](https://github.com/srfahd/erdos-778/blob/14376145801dfd12a63b7e4b487e25ce09c3a83e/fifteen.md), [16](https://github.com/srfahd/erdos-778/blob/14376145801dfd12a63b7e4b487e25ce09c3a83e/win16.md) and [17](https://github.com/srfahd/erdos-778/blob/14376145801dfd12a63b7e4b487e25ce09c3a83e/win17.md), are independent of this build. AfwAllah's repository later added computer-assisted proofs for [18](https://github.com/srfahd/erdos-778/blob/527461b2550928c136e966458b98c1b7b4f02a1f/win18.md), [19](https://github.com/srfahd/erdos-778/blob/527461b2550928c136e966458b98c1b7b4f02a1f/win19.md) and [20](https://github.com/srfahd/erdos-778/blob/527461b2550928c136e966458b98c1b7b4f02a1f/win20.md), so its results now cover orders 4 through 20. His [one-interruption star defense](https://github.com/srfahd/erdos-778/blob/0cae054dc8eba44141436c4bc9724beb5615facc/starinterrupt.md) concerns moves **missing one vertex** while spokes remain. The Rows theorem counts moves **touching either of two vertices** while interior edges remain. No priority claim is made.
* On 23 December 2026 AfwAllah published [a gap at distance five](https://github.com/srfahd/erdos-778/blob/527461b2550928c136e966458b98c1b7b4f02a1f/gapfive.md). If Alice wins at an odd $m\ge3$, then Bob wins at $m+5$. For $m\equiv3\pmod4$ that proof uses [`star_strong_iff`](intervals/Star/Sharp.lean#L36-L40) from this repository. The lower density bound remains $3/4$. That result and the finite ones above are not part of this build.
* [Game.lean](Star/Game.lean) and [Frequency.lean](Star/Frequency.lean) contain extracts adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures). The source notices and [Apache 2.0 license](LICENSE-Apache-2.0) for those extracts are included.

The proofs, computation and exposition were developed with AI assistance. Lean checks the stated propositions under their definitions. The correspondence with the problem and the informal explanations remain open to independent review.
