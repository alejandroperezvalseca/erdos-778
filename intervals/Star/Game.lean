/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Extracted and adapted from google-deepmind/formal-conjectures,
   FormalConjectures/ErdosProblems/778.lean. Only the definitions used
   for the star game are retained. The import is reduced for this proof. -/
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Erdos778

/-- The edges of the complete graph $K_n$ on `Fin n`. -/
abbrev boardEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

theorem card_boardEdges (n : ℕ) : (boardEdges n).card = n.choose 2 := by
  rw [boardEdges, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/--
`FirstWins n p q win fuel firstToMove red blue` says that the first player can force
`win red' blue'`, where `red'` and `blue'` are the final edge sets of the first and the second
player, starting from the position in which they have claimed `red` and `blue`.

On a turn of the first player (`firstToMove = true`) the first player chooses `min p k` of the
`k` unclaimed edges; on a turn of the second player they choose `min q k` of them. The first
player needs one choice that works, and must win against every choice of the second player.
The game ends when every edge is claimed. Starting with `fuel` equal to the number of edges is
enough when `1 ≤ p` and `1 ≤ q`, because every move then claims at least one edge.

The second player wins exactly when `FirstWins` fails: the game is finite, so the second player
then has a strategy that forces `¬ win red' blue'`.
-/
def FirstWins (n p q : ℕ) (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) :
    ℕ → Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges n \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins n p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins n p q win fuel true red (blue ∪ S)

/-- The first player wins the biased game on $K_n$ with `p` edges per first-player turn, `q`
edges per second-player turn, and winning condition `win` for the first player. -/
def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅

/-- The graph on `Fin n` with edge set `s`. -/
abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

open scoped Classical in
/-- Alice wins the degree game `Star(n)`: one edge per turn each, and Alice wins if the maximum
degree of her graph is strictly larger than that of Bob's graph. -/
def AliceWinsStar (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).maxDegree < (graphOf red).maxDegree

end Erdos778
