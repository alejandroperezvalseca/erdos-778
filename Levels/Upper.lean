/- A self-contained bound on the degree the second player can guarantee. -/
import Levels.Potential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

open Finset Erdos778
namespace Levels
open Star Real

private theorem multipliers {z : ℝ} (hz : 0 ≤ z) :
    exp (-z - z^2/2) ≤ 1 ∧ exp (-z - z^2/2) + exp (z - z^2/2) ≤ 2 := by
  constructor
  · rw [exp_le_one_iff]
    nlinarith
  · have h := cosh_le_exp_half_sq z
    rw [cosh_eq] at h
    rw [exp_sub,exp_sub,←add_div,div_le_iff₀ (exp_pos _)]
    linarith

theorem potential {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    z * (2*(b n : ℝ) - (n-1 : ℝ)) - (n-1 : ℝ)*z^2/2 ≤ log n := by
  let q := exp (-z-z^2/2)
  let r := exp (z-z^2/2)
  have qp : 0 < q := exp_pos _
  have rp : 0 < r := exp_pos _
  have a := Weights.strategy (boardEdges n) (w:=fun _ => 1)
    (fun _ => zero_le_one) qp.le (multipliers hz).1 rp.le (multipliers hz).2
  obtain ⟨R,B,he,hd,⟨x,_,hx⟩,hw⟩ := Play.duel (attain hn) a (by decide)
  have hv : q ^ score R x * r ^ score B x ≤ (n : ℝ) := by
    have eq : boardEdges n \ B = R := by
      rw [← he]
      ext e
      simp only [mem_sdiff,mem_union]
      have h : e ∈ R → e ∉ B := fun h => disjoint_left.mp hd h
      grind
    rw [Weights.value,eq] at hw
    simp at hw
    exact (single_le_sum (f:=fun i => q ^ score R i * r ^ score B i)
      (fun _ _ => by positivity) (mem_univ x)).trans hw
  have hl := log_le_log (by positivity) hv
  unfold q r at hl
  rw [← exp_nat_mul,←exp_nat_mul,←exp_add,log_exp] at hl
  have hpart := score_partition he hd x
  have sum : (score R x : ℝ) + score B x + 1 = n := by exact_mod_cast hpart
  have high : (b n : ℝ) ≤ score B x := by exact_mod_cast (show b n ≤ score B x by omega)
  calc
    _ ≤ z * (2*(score B x : ℝ) - (n-1 : ℝ)) - (n-1 : ℝ)*z^2/2 := by gcongr
    _ = (score R x : ℝ)*(-z-z^2/2) + (score B x : ℝ)*(z-z^2/2) := by rw [←sum]; ring
    _ ≤ _ := hl

theorem upper {n : ℕ} (hn : 0 < n) :
    2*(b n : ℝ) ≤ (n-1 : ℝ) + √(2*(n-1 : ℝ)*log n) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases h : 2*(b n : ℝ) ≤ (n-1 : ℝ)
  · exact h.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  have p : 0 < (n-1 : ℝ) := by
    obtain ⟨_,_,_,_,q⟩ := Play.one_result (attain hn)
    have hi : 0 < b n := by
      by_contra! h'
      have hz : (b n : ℝ) ≤ 0 := by exact_mod_cast h'
      linarith
    have : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    linarith
  let d : ℝ := 2*(b n : ℝ) - (n-1 : ℝ)
  have hp := potential hn (z:=d/(n-1 : ℝ)) (div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) p.le)
  change d/(n-1 : ℝ) * d - (n-1 : ℝ)*(d/(n-1 : ℝ))^2/2 ≤ log n at hp
  have he : d^2 ≤ 2*(n-1 : ℝ)*log n := by
    field_simp at hp
    linarith
  exact sub_le_iff_le_add'.mp (le_sqrt_of_sq_le he)

end Levels
