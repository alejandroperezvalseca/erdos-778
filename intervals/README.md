# Four consecutive orders in the star game

This is a Lean 4 proof of a partial result on [Erdős 778(iii)](https://www.erdosproblems.com/778). Alice and Bob alternately claim single edges of $K_n$, Alice first. When all edges have been claimed, Alice wins exactly if her maximum degree is strictly greater than Bob's. A tie is a win for Bob.

**Theorem.** For every $j\ge4$, Bob wins on at least three of $K_j,K_{j+1},K_{j+2},K_{j+3}$. In particular two distinct winning orders for Alice in this range must be at least four apart. The proof covers intervals crossing a multiple of four. For instance, it rules out simultaneous wins for Alice at 19 and 22 without deciding either of these games.

```lean
theorem star_four_consecutive (j : ℕ) (hj : 4 ≤ j) :
    3 ≤ ((Ico j (j+4)).filter (fun n => ¬ AliceWinsStar n)).card
```

The statement in [Star/Interval.lean](Star/Interval.lean) uses [the original strict degree comparison](Star/Game.lean). The finite perfect-information game is determined, so failure of Alice's winning condition under optimal play means Bob can prevent a strict win. The conjecture that Bob wins at every order $n\ge4$ remains open in this work.

## What changes

[Malekshahian and Spiro, Propositions 9 and 10](https://arxiv.org/pdf/2410.18304) proved that an Alice win at $m\ge3$ rules out Alice wins at $m+1$ and $m+2$. [AfwAllah](https://github.com/srfahd/erdos-778/blob/8ac2617069a4521ec25b9758167e47300a26943b/degree.md) proved the $m+3$ step for $m\ge4$ with $m\not\equiv3\pmod4$, and obtained lower density $3/4$ for Bob. See also [the submission](https://erdosproblemaday.com/submission/ue68sd). That density bound already follows from blocks starting at $4k$. It is unchanged here.

The additional step is `Erdos778.star_add_three_of_mod_four_eq_three` for $m\equiv3\pmod4$, $m\ge7$. Its key input is a strategy that simultaneously forces a strict win and maximum degree at least $(m+3)/2$ whenever Alice can win at that order. This asks for a large degree, even if the difference of the two maximum degrees is only one.

[Star/Sharp.lean](Star/Sharp.lean) gives three additional formulations.

| Declaration in `Erdos778` | Statement |
|---|---|
| `star_strong_iff` | For $n\ge4$, Alice can win if and only if she can force $\Delta_R>\Delta_B$ and $2\Delta_R\ge n+2$ in the same game. |
| `star_interval_lower` | For $j\ge3$ and every length $L$, at least $\lfloor 3L/4\rfloor$ of the orders in $[j,j+L)$ are wins for Bob. |
| `star_four_consecutive_iff` | The four-order conclusion holds exactly for $j\ge3$. At smaller nonnegative starting orders both 2 and 3 occur, and Alice wins at both. |

To settle the endpoint, [Endpoint](Star/Gap/Endpoint.lean) includes a short defense on six vertices. After Alice takes $01$, Bob takes $02$. For each of the 13 possible next red edges, the proof gives a blue reply, five pairs and one singleton. Lean checks all $13\cdot2^5$ choices for red after conceding that singleton. These small winners were already known.

## Why a finite check proves a statement for every order

Let $m=4k+3$, $h=(m-1)/2$ and $x_i=d_R(i)-h$ at the end of the game. With $M=\max_i x_i$ and $b=\min_i x_i$, a strict win is $M+b\ge1$. Call it strong if also $M\ge2$. The sum of the $x_i$ is one. Hence a strict win of height one is a single 1 and otherwise zero.

1. [Positions](Star/Gap/Position.lean) consist of a free graph, a turn and credits $p_i$ that start at $h$ on the board. A blue move lowers the credits at its two endpoints by one. A red move leaves them alone. A position is intermediate if red can force a strict win but cannot force a strong one. Every nonterminal intermediate position has an intermediate child. The only terminal possibility is the unit vector with blue to move.
2. [The list](Star/Gap/Atlas.lean) has 32 small templates. A template permits relabelling and arbitrarily many additional columns in even number. Each column is a new vertex of credit one joined to rows 0 and 1. Each row gains half the column count in credit. Only an upper bound on the intermediate positions is needed.
3. [Closure](Star/Gap/Closure.lean) reverses one move. At most two column vertices can be touched. If columns are present, expose two, including all touched ones. The rest form an even reserve. At most two other labels are needed for fresh endpoints. [The verifier](Star/Gap/Rule.lean) generates every possible restoration of a free edge on each of the two finite boards and requires a complete list of answers.
4. [The eight tables](Star/Gap/All.lean) contain 1,118 answers. In 151 cases the restored position is another allowed template up to a checked permutation. The other 967 are excluded by explicit strategies. In 963 cases a move followed by pairs suffices. Four require a response to each possible reply before using pairs. [Plan](Star/Gap/Plan.lean) checks every transversal, giving the opponent any last singleton. [Terminal](Star/Gap/Terminal.lean) verifies the resulting inequalities.
5. [Padding](Star/Gap/Pad.lean) lifts these exclusions to every even reserve. Pair within each row separately. In the moving player's coordinates the old margins can only improve, and new coordinates are at least $-1$. The witness for red has height at least two with pairwise sums at least one. For blue it has height at least one in the negated coordinates with sums at least zero. Both guarantees survive adding the reserve. [Play](Star/Play.lean) justifies interleaving strategies and removing auxiliary passes.
6. [A complete board](Star/Gap/Full.lean) of order at least seven has at least 21 edges and no vertex of degree two. A bare template has fewer than 21 edges and every nonempty reserve gives a degree-two vertex. Thus the initial board cannot be intermediate. [Strategy](Star/Gap/Strategy.lean) carries the resulting strategy back to `BiasedFirstWins`.

[Ticket](Star/Gap/Ticket.lean) now uses the stronger degree on a core of $m$ vertices, inside a board of order $m+1$ with an extra cell worth one red point at a marked vertex. Remove an endpoint of Alice's first move, choosing the mark if involved. Bob plays first on the core with colors reversed. Outside, pair the two cells at the mark if both are available, and limit red to at most half the remaining cells rounded up. Every core vertex receives at most one exterior red point. The removed vertex has red score at most $1+\lceil m/2\rceil=(m+3)/2$, hence at most the core blue maximum $D$. Every core red score is at most $D$, and at a blue maximizer it is at most $m-D$. The extreme red scores sum to at most $m$.

Finally [remove_pair](Star/Pair.lean) handles $K_{m+3}$. Answer the opening $ub$ by $uv$, use $vb$ as the marked cell at $b$ in the remaining $m+1$ vertices, and pair $ux$ with $vx$ for every other interior vertex $x$. This completes the distance-three exclusion. The interval statements follow by counting.

## Reproduction

Use elan with the pinned [Lean toolchain](lean-toolchain), Git and Python 3. From the extracted directory, run

```sh
set -e
sha256sum -c SHA256SUMS
export LEAN_NUM_THREADS=1
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Star.lean Star/*.lean Star/Gap/*.lean | sort -u)
lake --no-cache build
python3 check.py
```

For a quick, optional check of the finite data alone, run `python3 audit_tables.py`. This needs only Python 3.

The cache step fetches prebuilt dependencies. It can be omitted if they are available locally. [Verification notes](VERIFY.md) include a lower-memory build sequence, the recorded checks and the kernel replay. The tables are included as Lean data. No external solver, certificate generator or previous release is needed.

## Sources

AfwAllah also reports [a computer-assisted proof at order 18](https://github.com/srfahd/erdos-778/blob/2c8acecbd46c69f9d29daf16cd04d307ef2c0d40/win18.md). That finite result is independent of this formalization. No result for a specific order above six is needed as an input.

The [earlier package](https://github.com/alejandroperezvalseca/erdos-778/tree/7f72967eba89fba039ae610eab354eebc84e34c8) formalized the aligned blocks and the density bound. Earlier Lean proofs of the one- and two-step implications and the $2/3$ bound include [YeiSimon](https://github.com/YeiSimon/erdos-778-variants/tree/c56d09764702bc6df502758a127a4e789a4b9083) and [Wildberger and Sood](https://github.com/TWildberger/erdos-778-star/tree/8efd3b6f7e1358a60ce4a315d207c2e97dda8fa7). For the stronger conjecture about regular graphs see [Cambie and Provoost, Conjecture 7](https://arxiv.org/abs/2505.03497). Results about largest cliques in the same problem concern a different payoff.

[Game](Star/Game.lean) and [Frequency](Star/Frequency.lean) contain extracts adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/103d1743c259b8e7cc83f9100bf7194422c024a5/FormalConjectures/ErdosProblems/778.lean). Their notices and the [Apache 2.0 license](LICENSE-Apache-2.0) are included. Proof development, computation and exposition used AI assistance. The formal checks cover the stated propositions under their definitions. Historical priority and the informal interpretation remain open to independent review.
