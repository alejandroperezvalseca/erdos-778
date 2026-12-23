/-
Erdős 778(iii), the star game. The two shorter transfers are due to
Malekshahian and Spiro. AfwAllah's transfer by three covers every starting
order except 3 modulo 4. Here we also obtain that missing residue for m ≥ 7.
-/
import Star
import Star.Gap.All
import Star.Gap.Ticket

open Finset
open scoped Classical
namespace Erdos778

/-- The exceptional starting orders. In particular this rules out a pair
    of Alice wins at 4k+3 and 4k+6, for every k ≥ 1. -/
theorem star_add_three_of_mod_four_eq_three {m : ℕ} (hm : 7 ≤ m) (hr : m % 4 = 3)
    (win : AliceWinsStar m) : ¬ AliceWinsStar (m+3) := by
  apply Star.Gap.transfer hm hr
  intro H hc
  exact Star.Gap.strong (by omega) (by omega)
    (Star.copy_first (by omega) win hc)

/-- No two strict first-player wins at distance three, from order 4 on. -/
theorem star_add_three_all {m : ℕ} (hm : 4 ≤ m) (win : AliceWinsStar m) :
    ¬ AliceWinsStar (m+3) := by
  by_cases hr : m % 4 = 3
  · exact star_add_three_of_mod_four_eq_three (by omega) hr win
  · exact star_add_three (by omega) hr win

/-- Two distinct Alice wins at orders at least four must be at least
    four apart. -/
theorem star_separation {m n : ℕ} (hm : 4 ≤ m) (hlt : m < n)
    (am : AliceWinsStar m) (an : AliceWinsStar n) : m+4 ≤ n := by
  by_contra h
  have cases : n = m+1 ∨ n = m+2 ∨ n = m+3 := by omega
  rcases cases with rfl | rfl | rfl
  · exact star_add_one (by omega) am an
  · exact star_add_two (by omega) am an
  · exact star_add_three_all hm am an

/-- At most one Alice win in any interval [j,j+4), without an alignment
    hypothesis on j. -/
theorem star_interval_unique {j m n : ℕ} (hj : 4 ≤ j)
    (hm : m ∈ Ico j (j+4)) (hn : n ∈ Ico j (j+4))
    (am : AliceWinsStar m) (an : AliceWinsStar n) : m = n := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hm
  obtain ⟨hl',hu'⟩ := mem_Ico.mp hn
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · have := star_separation (by omega) h am an; omega
  · have := star_separation (by omega) h an am; omega

/-- Bob wins at least three of j, j+1, j+2, j+3 for each j ≥ 4. -/
theorem star_four_consecutive (j : ℕ) (hj : 4 ≤ j) :
    3 ≤ ((Ico j (j+4)).filter (fun n => ¬ AliceWinsStar n)).card := by
  have unique : ((Ico j (j+4)).filter AliceWinsStar).card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm n hn
    obtain ⟨hm,am⟩ := mem_filter.mp hm
    obtain ⟨hn,an⟩ := mem_filter.mp hn
    exact star_interval_unique hj hm hn am an
  have h := card_filter_add_card_filter_not (s:=Ico j (j+4)) AliceWinsStar
  rw [Nat.card_Ico] at h
  omega

end Erdos778
