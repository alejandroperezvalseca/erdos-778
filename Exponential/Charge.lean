/- The reserve at vertex i includes its remaining degree.
Dropping any incidence pays for part of the recursive budget. -/
import Prefix
import Levels.Upper

open Finset Erdos778 Star Degree Real
noncomputable section
namespace PrefixGame.ExpLayer

variable {n : ℕ} {U V : Edges (Fin n)} {x : Fin n → ℝ} {e f : Sym2 (Fin n)}
    {z d : ℝ}

def weight (z : ℝ) (U : Edges (Fin n)) (x : Fin n → ℝ) (i : Fin n) :=
  exp (z*x i + (score U i : ℝ)*z^2/2)

def credit (z d : ℝ) := exp (z*(d-1))*(exp (z^2/2)-1)

def price (n : ℕ) (z : ℝ) := (n : ℝ)*exp (z + n*z^2/2)

def take (x : Fin n → ℝ) (f : Sym2 (Fin n)) (i : Fin n) := x i + bit f i

def away (x : Fin n → ℝ) (e : Sym2 (Fin n)) (i : Fin n) := x i - bit e i

def allowed (d : ℝ) (x : Fin n → ℝ) (e : Sym2 (Fin n)) :=
  ∀ i ∈ e, x i + 1 ≤ d

theorem credit_pos (hz : 0 < z) (d : ℝ) : 0 < credit z d :=
  mul_pos (exp_pos _) (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)))

theorem score_after (hf : f ∈ U) (i : Fin n) :
    (score U i : ℝ) = score (U.erase f) i + bit f i := by
  have p := Levels.Weights.add_edge (notMem_erase f U) i
  rw [insert_erase hf] at p
  unfold bit
  by_cases h : i ∈ f <;> simp only [h, ite_true, ite_false] at p ⊢ <;> exact_mod_cast p

theorem mono (sub : V ⊆ U) (x : Fin n → ℝ) (z : ℝ) (i : Fin n) :
    weight z V x i ≤ weight z U x i := by
  have h := score_mono sub i
  unfold weight
  gcongr

theorem drop (hz : 0 ≤ z) (hf : f ∈ U) (bad : ¬allowed d x f) :
    ∑ i, weight z (U.erase f) x i + credit z d ≤ ∑ i, weight z U x i := by
  unfold allowed at bad
  push Not at bad
  obtain ⟨i,hi,lt⟩ := bad
  have h : exp (z*(d-1)) ≤ weight z (U.erase f) x i := by
    unfold weight
    rw [exp_le_exp]
    exact (mul_le_mul_of_nonneg_left (show d-1 ≤ x i by linarith) hz).trans
      (le_add_of_nonneg_right (by positivity))
  have g : weight z U x i = weight z (U.erase f) x i * exp (z^2/2) := by
    unfold weight
    rw [score_after hf, ←exp_add]
    simp only [bit,hi,ite_true]
    congr 1
    ring
  have ge : 0 ≤ exp (z^2/2)-1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  have hi' : credit z d ≤ weight z U x i - weight z (U.erase f) x i := by
    rw [g, credit]
    have := mul_le_mul_of_nonneg_right h ge
    linarith
  have tot := single_le_sum (f:=fun v => weight z U x v - weight z (U.erase f) x v)
    (fun v _ => sub_nonneg.mpr (mono (erase_subset _ _) _ _ _)) (mem_univ i)
  rw [sum_sub_distrib] at tot
  linarith

theorem paid (hz : 0 ≤ z) (hf : f ∈ U) (bad : ¬allowed d x f)
    (hg : allowed d x e) :
    ∑ i, weight z ((U.erase f).erase e) (take x e) i + credit z d ≤
    ∑ i, weight z (U.erase e) (take x e) i := by
  obtain rfl|hne := eq_or_ne f e
  · contradiction
  have hfe : f ∈ U.erase e := mem_erase.mpr ⟨hne,hf⟩
  have bad' : ¬allowed d (take x e) f := by
    intro g
    apply bad
    intro i hi
    have := g i hi
    unfold take at this
    have : 0 ≤ bit e i := by unfold bit; split <;> norm_num
    linarith
  rw [erase_right_comm]
  exact drop hz hfe bad'

end PrefixGame.ExpLayer
