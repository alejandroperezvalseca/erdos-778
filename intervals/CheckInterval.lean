import Star.Sharp

/- Restate the conclusion directly to catch any mismatch of names, range
   and inequality direction. -/
open Finset Erdos778
open scoped Classical

example (j : ℕ) (hj : 4 ≤ j) :
    3 ≤ ((Ico j (j+4)).filter (fun n => ¬ AliceWinsStar n)).card :=
  star_four_consecutive j hj

example (n : ℕ) (hn : 7 ≤ n) (hr : n % 4 = 3) (a : AliceWinsStar n) :
    ¬ AliceWinsStar (n+3) :=
  star_add_three_of_mod_four_eq_three hn hr a

example (j : ℕ) :
    3 ≤ ((Ico j (j+4)).filter (fun n => ¬ AliceWinsStar n)).card ↔ 3 ≤ j :=
  star_four_consecutive_iff j

example (n : ℕ) (hn : 4 ≤ n) (a : AliceWinsStar n) :
    BiasedFirstWins n 1 1 (fun r b =>
      (graphOf b).maxDegree < (graphOf r).maxDegree ∧
      n + 2 ≤ 2 * (graphOf r).maxDegree) :=
  (star_strong_iff hn).mp a

#check Erdos778.star_add_one
#print axioms Erdos778.star_add_one
#check Erdos778.star_add_two
#print axioms Erdos778.star_add_two
#check Erdos778.star_add_three
#print axioms Erdos778.star_add_three
#check Star.Gap.classify
#print axioms Star.Gap.classify
#check Star.Gap.covers_atlas
#print axioms Star.Gap.covers_atlas
#check Star.Gap.strong
#print axioms Star.Gap.strong
#check Star.Gap.transfer
#print axioms Star.Gap.transfer
#check Erdos778.star_add_three_of_mod_four_eq_three
#print axioms Erdos778.star_add_three_of_mod_four_eq_three
#check Erdos778.star_add_three_all
#print axioms Erdos778.star_add_three_all
#check Erdos778.star_separation
#print axioms Erdos778.star_separation
#check Erdos778.star_interval_unique
#print axioms Erdos778.star_interval_unique
#check Erdos778.star_four_consecutive
#print axioms Erdos778.star_four_consecutive
#check Star.Gap.raise_strategy
#print axioms Star.Gap.raise_strategy
#check Erdos778.star_strong_iff
#print axioms Erdos778.star_strong_iff
#check Star.Gap.tiny
#print axioms Star.Gap.tiny
#check Star.Gap.six
#print axioms Star.Gap.six
#check Erdos778.star_separation_from_three
#print axioms Erdos778.star_separation_from_three
#check Erdos778.star_interval_lower
#print axioms Erdos778.star_interval_lower
#check Erdos778.star_four_consecutive_iff
#print axioms Erdos778.star_four_consecutive_iff
