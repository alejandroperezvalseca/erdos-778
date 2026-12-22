/- Only ordinary edges enter the quadratic accounting. -/
import Centers.Edges

open Finset Erdos778 Star Degree
noncomputable section
namespace Centers
variable {n : ℕ} {e f : Sym2 (Fin n)} {Z : Finset (Fin n)} {L : ℝ}
    {t u : Fin n → ℝ}

def bank (L : ℝ) (t u : Fin n → ℝ) : ℝ :=
  ∑ i, ((max (t i) 0)^2 + L*(max (u i) 0)^2)

def outChange (Z : Finset (Fin n)) (t : Fin n → ℝ) (b : Fin n → ℝ) (i : Fin n) :=
  if i ∈ Z then t i else t i + b i

def rowChange (Z : Finset (Fin n)) (u : Fin n → ℝ) (b : Fin n → ℝ) (i : Fin n) :=
  if i ∈ Z then u i + b i else u i

def ordLoad (Z : Finset (Fin n)) (L : ℝ) (t u : Fin n → ℝ) :=
  loads Z L u (fun i => max (t i) 0)

def fee (Z : Finset (Fin n)) (L : ℝ) (i : Fin n) : ℝ :=
  if i ∈ Z then L else 1

theorem upper_quad (z h : ℝ) :
    max (z+h) 0 ^ 2 ≤ max z 0 ^ 2 + 2 * max z 0 * h + h^2 := by
  have hh : max z 0 ^ 2 + 2 * max z 0 * h + h^2 = (max z 0 + h)^2 := by ring
  rw [hh]
  rcases le_total (z+h) 0 with hz|hz
  · rw [max_eq_right hz,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [max_eq_left hz]
  exact pow_le_pow_left₀ hz (add_le_add_left (le_max_left _ _) _) 2

theorem bit_gap (e f : Sym2 (Fin n)) (i : Fin n) :
    (bit f i - bit e i)^2 ≤ bit e i + bit f i := by
  unfold bit
  split <;> split <;> norm_num

theorem fee_le (he : e ∈ boardEdges n) (hr : reg Z e) (hL : 1 ≤ L) :
    cost (fee Z L) e ≤ L+1 := by
  obtain ⟨i,j,hj,hij,rfl⟩ := reg_pair he hr
  rw [cost_pair hij]
  simp only [fee,ite_eq_right hj]
  split <;> linarith

theorem bank_atom (hL : 1 ≤ L) (i : Fin n) :
    let b := fun j => bit f j - bit e j
    let w := ordLoad Z L t u i
    (max (outChange Z t b i) 0)^2 + L*(max (rowChange Z u b i) 0)^2
    ≤ (max (t i) 0)^2 + L*(max (u i) 0)^2 +
      2*(w * bit f i) - 2*(w * bit e i) +
      fee Z L i * bit e i + fee Z L i * bit f i := by
  dsimp only
  by_cases hz : i ∈ Z
  · simp only [outChange,rowChange,ordLoad,loads,fee,ite_eq_left hz]
    have hn : 0 ≤ L := by linarith
    have low := mul_le_mul_of_nonneg_left (upper_quad (u i) (bit f i - bit e i)) hn
    have gap := mul_le_mul_of_nonneg_left (bit_gap e f i) hn
    linarith only [low,gap]
  · simp only [outChange,rowChange,ordLoad,loads,fee,ite_eq_right hz]
    linarith only [upper_quad (t i) (bit f i-bit e i),bit_gap e f i]

theorem bank_step (hL : 1 ≤ L)
    (he : e ∈ boardEdges n) (hre : reg Z e)
    (hf : f ∈ boardEdges n) (hrf : reg Z f)
    (greedy : cost (ordLoad Z L t u) f ≤ cost (ordLoad Z L t u) e) :
    let b := fun i => bit f i - bit e i
    bank L (outChange Z t b) (rowChange Z u b) ≤ bank L t u + 2*(L+1) := by
  have cmp := sum_le_sum (s:=univ) (fun i (_ : i ∈ univ) =>
    bank_atom (t:=t) (u:=u) (Z:=Z) (e:=e) (f:=f) hL i)
  have he' := fee_le he hre hL
  have hf' := fee_le hf hrf hL
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at cmp
  unfold cost at greedy he' hf'
  dsimp only [bank]
  simp only [sum_add_distrib,← mul_sum]
  linarith only [cmp,he',hf',greedy]

end Centers
