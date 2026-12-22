/- Convert the mass invariant into an explicit bound for each vertex. -/
import Centers.Special
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset Erdos778 Star Degree Real
noncomputable section
namespace Centers

def extra (K η : ℝ) : ℝ :=
  (log (1+(1+η)*K) - K*log (1-η^2))/(-log (1-η))

private theorem estimate {K η : ℝ} (hη : 0 < η) (h1 : η < 1)
    (p q : ℕ) (hp : (p : ℝ) ≤ K) (h : (1+η)^p*(1-η)^q ≤ 1+(1+η)*K) :
    (p : ℝ) - q ≤ extra K η := by
  have hm : 0 < 1-η := by linarith
  have ha : 0 < 1+η := by linarith
  have hh : 0 < 1-η^2 := by nlinarith
  have ht : 0 < -log (1-η) := neg_pos.mpr (log_neg hm (by linarith))
  have hl := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
  have h0 := mul_le_mul_of_nonpos_right hp (log_nonpos hh.le (by nlinarith))
  have he : log (1-η^2) = log (1+η) + log (1-η) := by
    rw [← log_mul ha.ne' hm.ne']
    congr 1
    ring
  unfold extra
  rw [le_div_iff₀ ht]
  rw [he] at h0 ⊢
  linarith

namespace Special
variable {n : ℕ} {Z : Finset (Fin n)} {U : Edges (Fin n)}
    {η K : ℝ} {a : Special n}

theorem Paid.limit (hη : 0 < η) (h1 : η < 1)
    (h : Paid η Z U a) (hk : (Z.card : ℝ) ≤ K) (i : Fin n) :
    net a i ≤ extra K η := by
  have hK : 0 ≤ K := le_trans (by positivity) hk
  unfold net
  apply estimate hη h1
  · exact le_trans (Nat.cast_le.mpr (count h.sub i)) hk
  by_cases hi : i ∈ Z
  · have hh := (single_le_sum (f:=wt η Z a)
      (fun j _ => wt_nn hη h1 Z a j) (mem_univ i)).trans h.cap
    rw [wt,ite_eq_left hi] at hh
    linarith [mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ 1+η)]
  · rw [score_out h.sub hi,h.zero i hi,pow_zero,pow_zero,one_mul]
    exact le_add_of_nonneg_right (by positivity)

end Special
end Centers
