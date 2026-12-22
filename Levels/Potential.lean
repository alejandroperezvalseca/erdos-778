/- The usual exponential-weight defence in the one-sided degree game.
We first prove a general bound for multiplicative weights in this game. -/
import Levels.Guard
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace Levels.Weights
open Star
variable {n : ℕ} {U S : Edges (Fin n)} {w : Fin n → ℝ} {e : Sym2 (Fin n)} {q r : ℝ}

def update (w : Fin n → ℝ) (e : Sym2 (Fin n)) (c : ℝ) (x : Fin n) :=
  if x ∈ e then c * w x else w x

def mass (w : Fin n → ℝ) (e : Sym2 (Fin n)) :=
  ∑ x, if x ∈ e then w x else 0

def value (w : Fin n → ℝ) (q r : ℝ) (U S : Edges (Fin n)) :=
  ∑ x, w x * q ^ score (U \ S) x * r ^ score S x

theorem update_pos (a : ∀ x, 0 ≤ w x) (h : 0 ≤ q) (e : Sym2 (Fin n)) :
    ∀ x, 0 ≤ update w e q x := by
  intro x
  unfold update
  split_ifs
  · exact mul_nonneg h (a x)
  · exact a x

theorem mass_pos (a : ∀ x, 0 ≤ w x) (e : Sym2 (Fin n)) : 0 ≤ mass w e := by
  apply sum_nonneg
  intro i _
  split_ifs <;> simp [a]

theorem update_total (w : Fin n → ℝ) (e : Sym2 (Fin n)) (q : ℝ) :
    ∑ x, update w e q x = ∑ x, w x + (q - 1) * mass w e := by
  rw [mass,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold update
  split_ifs <;> ring

theorem loss (a : ∀ x, 0 ≤ w x) (h : q ≤ 1) (e : Sym2 (Fin n)) :
    ∑ x, update w e q x ≤ ∑ x, w x := by
  rw [update_total]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (mass_pos a _))

theorem balanced (a : ∀ x, 0 ≤ w x) (hq : 0 ≤ q) (h : q ≤ 1) (hr : q+r ≤ 2)
    {f : Sym2 (Fin n)} (hf : mass w f ≤ mass w e) :
    ∑ x, update (update w e q) f r x ≤ ∑ x, w x := by
  have cmp : mass (update w e q) f ≤ mass w f := by
    apply sum_le_sum
    intro x _
    unfold update
    split_ifs <;> first | exact le_rfl | exact mul_le_of_le_one_left (a x) h
  have h₁ := mul_le_mul_of_nonneg_right (show r - 1 ≤ 1 - q by linarith)
    (mass_pos (update_pos a hq e) f)
  have h₂ := mul_le_mul_of_nonneg_left (cmp.trans hf) (sub_nonneg.mpr h)
  rw [update_total,update_total]
  linarith

theorem add_edge (he : e ∉ U) (x : Fin n) :
    score (insert e U) x = score U x + if x ∈ e then 1 else 0 := by
  by_cases hx : x ∈ e <;> simp [score,filter_insert,he,hx]

theorem red_edge (he : e ∈ U) (hs : S ⊆ U.erase e) :
    value w q r U S = value (update w e q) q r (U.erase e) S := by
  have hn : e ∉ S := fun h => notMem_erase _ _ (hs h)
  have eq : U \ S = insert e (U.erase e \ S) := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind
  have ne : e ∉ U.erase e \ S := by simp
  unfold value
  rw [eq]
  apply sum_congr rfl
  intro x _
  rw [add_edge ne]
  by_cases a : x ∈ e <;> simp only [update,a,↓reduceIte,pow_succ,Nat.add_zero]
  ring

theorem blue_edge (hs : S ⊆ U.erase e) :
    value w q r U (insert e S) = value (update w e r) q r (U.erase e) S := by
  have hn : e ∉ S := fun h => notMem_erase _ _ (hs h)
  have eq : U \ insert e S = U.erase e \ S := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind
  unfold value
  rw [eq]
  apply sum_congr rfl
  intro x _
  rw [add_edge hn]
  by_cases a : x ∈ e <;> simp only [update,a,↓reduceIte,pow_succ,Nat.add_zero]
  ring

theorem strategy (U : Edges (Fin n)) (a : ∀ x, 0 ≤ w x) (hq : 0 ≤ q)
    (h : q ≤ 1) (hr : 0 ≤ r) (hs : q+r ≤ 2) :
    Play false U false (fun S => value w q r U S ≤ ∑ x, w x) := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    by_cases ne : U.Nonempty
    · obtain ⟨e,he,best⟩ := exists_max_image U (mass w) ne
      apply Play.take he
      apply Play.weaken (P:=fun S => value (update w e q) q r (U.erase e) S ≤ ∑ x, w x)
      · by_cases ne' : (U.erase e).Nonempty
        · apply Play.attack ne'
          intro f hf
          have sub : (U.erase e).erase f ⊂ U :=
            lt_of_le_of_lt (erase_subset _ _) (erase_ssubset he)
          apply (ih _ sub (update_pos (update_pos a hq e) hr f)).weaken
          intro S hS hv
          rw [blue_edge hS]
          exact hv.trans (balanced a hq h hs (best f (mem_erase.mp hf).2))
        · rw [not_nonempty_iff_eq_empty.mp ne']
          exact Play.done (by simpa [value] using loss a h e)
      · intro S hS hv
        rwa [red_edge he hS]
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact Play.done (by simp [value])

end Levels.Weights
