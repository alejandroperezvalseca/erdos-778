/- The original payoff, arbitrary interval lengths and the exact starting
   point of the four-consecutive statement. -/
import Star.Interval
import Star.Gap.Endpoint

open Finset
open scoped Classical
namespace Erdos778

private theorem forget_bound {n f : ℕ} {t : Bool} {R B : Star.Edges (Fin n)}
    (h : FirstWins n 1 1 (fun r b =>
      (graphOf b).maxDegree < (graphOf r).maxDegree ∧
      n + 2 ≤ 2 * (graphOf r).maxDegree) f t R B) :
    FirstWins n 1 1 (fun r b => (graphOf b).maxDegree < (graphOf r).maxDegree) f t R B := by
  induction f generalizing t R B with
  | zero => exact h.1
  | succ k ih =>
    rw [FirstWins] at h ⊢
    split at h
    · rename_i he
      simp only [he,↓reduceIte]
      exact h.1
    · rename_i he
      simp only [he,↓reduceIte]
      cases t with
      | true =>
        simp only [↓reduceIte] at h ⊢
        obtain ⟨S,hS,hc,step⟩ := h
        exact ⟨S,hS,hc,ih step⟩
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
        exact fun S hS hc => ih (h S hS hc)

/-- Starting at four, requiring the winner to attain degree at least
    ⌈(n+2)/2⌉ does not affect Alice's ability to force a strict win. -/
theorem star_strong_iff {n : ℕ} (hn : 4 ≤ n) :
    AliceWinsStar n ↔ BiasedFirstWins n 1 1 (fun r b =>
      (graphOf b).maxDegree < (graphOf r).maxDegree ∧
      n + 2 ≤ 2 * (graphOf r).maxDegree) :=
  ⟨Star.Gap.raise_strategy hn, fun h => forget_bound h⟩

theorem star_separation_from_three {m n : ℕ} (hm : 3 ≤ m) (hlt : m < n)
    (am : AliceWinsStar m) (an : AliceWinsStar n) : m+4 ≤ n := by
  by_cases h : 4 ≤ m
  · exact star_separation h hlt am an
  have em : m = 3 := by omega
  by_contra hn
  have cases : n = m+1 ∨ n = m+2 ∨ n = 6 := by omega
  rcases cases with rfl | rfl | rfl
  · exact star_add_one hm am an
  · exact star_add_two hm am an
  · exact Star.Gap.six an

/-- Among any L consecutive orders starting at j ≥ 3, Bob wins at
    least ⌊3L/4⌋ times. -/
theorem star_interval_lower (j L : ℕ) (hj : 3 ≤ j) :
    3*L/4 ≤ ((Ico j (j+L)).filter (fun n => ¬ AliceWinsStar n)).card := by
  let f (n : ℕ) := (n-j)/4
  have bound : ((Ico j (j+L)).filter AliceWinsStar).card ≤ (range ((L+3)/4)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      simp only [mem_coe,mem_filter,mem_Ico,mem_range] at ha ⊢
      unfold f
      omega
    · intro a ha b hb he
      simp only [mem_coe,mem_filter,mem_Ico] at ha hb
      unfold f at he
      by_contra ne
      rcases lt_or_gt_of_ne ne with hl | hl
      · have := star_separation_from_three (by omega) hl ha.2 hb.2
        omega
      · have := star_separation_from_three (by omega) hl hb.2 ha.2
        omega
  rw [card_range] at bound
  have eq := card_filter_add_card_filter_not (s:=Ico j (j+L)) AliceWinsStar
  rw [Nat.card_Ico] at eq
  omega

/-- The lower endpoint three is best possible. Both 2 and 3 are strict
    first-player wins, so every earlier four-term interval fails. -/
theorem star_four_consecutive_iff (j : ℕ) :
    3 ≤ ((Ico j (j+4)).filter (fun n => ¬ AliceWinsStar n)).card ↔ 3 ≤ j := by
  constructor
  · intro h
    by_contra hj
    have eq := card_filter_add_card_filter_not (s:=Ico j (j+4)) AliceWinsStar
    rw [Nat.card_Ico] at eq
    have le : ((Ico j (j+4)).filter AliceWinsStar).card ≤ 1 := by omega
    have two : 2 ∈ (Ico j (j+4)).filter AliceWinsStar :=
      mem_filter.mpr ⟨mem_Ico.mpr (by omega),Star.Gap.tiny (.inl rfl)⟩
    have three : 3 ∈ (Ico j (j+4)).filter AliceWinsStar :=
      mem_filter.mpr ⟨mem_Ico.mpr (by omega),Star.Gap.tiny (.inr rfl)⟩
    exact (by decide : (2 : ℕ) ≠ 3) (card_le_one.mp le _ two _ three)
  · exact star_interval_lower j 4

end Erdos778
