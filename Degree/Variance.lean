/- A potential for the player trying to force a large degree. -/
import Star.Copy
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open Finset Erdos778 Star
noncomputable section
namespace Degree
variable {n : ℕ} {a : ℝ} {e f : Sym2 (Fin n)} {y : Fin n → ℝ}

def weight (a t : ℝ) : ℝ := max (3*a+t) 0

def energy (a : ℝ) (y : Fin n → ℝ) := ∑ x, weight a (y x) ^ 2

def bit (e : Sym2 (Fin n)) (x : Fin n) : ℝ := if x ∈ e then 1 else 0

def mass (a : ℝ) (y : Fin n → ℝ) (e : Sym2 (Fin n)) :=
  ∑ x, weight a (y x) * bit e x

def shift (y : Fin n → ℝ) (e f : Sym2 (Fin n)) (x : Fin n) :=
  y x + bit e x - bit f x

theorem bit_pair {x z : Fin n} (hx : x ≠ z) (u : Fin n) :
    bit s(x,z) u = (if u=x then 1 else 0) + (if u=z then 1 else 0) := by
  by_cases h : u=x
  · subst u
    simp [bit,hx]
  · simp [bit,Sym2.mem_iff,h]

theorem mass_pair {x z : Fin n} (hx : x ≠ z) :
    mass a y s(x,z) = weight a (y x) + weight a (y z) := by
  simp_rw [mass,bit_pair hx,mul_add,sum_add_distrib]
  simp

theorem endpoints (he : e ∈ boardEdges n) : ∑ x, bit e x = 2 := by
  rw [← board_univ] at he
  induction e using Sym2.inductionOn with
  | _ x z =>
    simp_rw [bit_pair (mem_board.mp he).2.2, sum_add_distrib]
    simp
    norm_num

theorem shift_sum (he : e ∈ boardEdges n) (hf : f ∈ boardEdges n) :
    ∑ x, shift y e f x = ∑ x, y x := by
  simp only [shift,sum_sub_distrib,sum_add_distrib,endpoints he,endpoints hf,add_sub_cancel_right]

theorem fresh (he : e ∈ boardEdges n) (hne : f ≠ e) : ∃ x ∈ e, x ∉ f := by
  rw [← board_univ] at he
  induction e using Sym2.inductionOn with
  | _ x z =>
    have hx := (mem_board.mp he).2.2
    induction f using Sym2.inductionOn with
    | _ v w =>
      rw [ne_eq,Sym2.eq_iff] at hne
      by_cases h : x ∈ s(v,w)
      · refine ⟨z,by simp,?_⟩
        simp only [Sym2.mem_iff] at h ⊢
        grind
      · exact ⟨x,by simp,h⟩

theorem tangent (a t d : ℝ) :
    weight a t ^ 2 + 2 * weight a t * d ≤ weight a (t+d) ^ 2 := by
  by_cases h : 0 ≤ 3*a+t
  · rw [weight,max_eq_left h]
    by_cases g : 0 ≤ 3*a+(t+d)
    · rw [weight,max_eq_left g]
      nlinarith [sq_nonneg d]
    · have h' : 3*a+t+2*d ≤ 0 := by linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h h', sq_nonneg (weight a (t+d))]
  · rw [weight,max_eq_right (le_of_not_ge h)]
    simpa using sq_nonneg (weight a (t+d))

theorem gain {t : ℝ} (h : 0 < weight a t) :
    weight a (t+1) ^ 2 = weight a t ^ 2 + 2 * weight a t + 1 := by
  unfold weight at *
  have pos : 0 ≤ 3*a+t := by simpa using (le_of_lt (by simpa using h : 0 < 3*a+t))
  rw [max_eq_left pos,max_eq_left (show 0 ≤ 3*a+(t+1) by linarith)]
  ring

theorem growth (he : e ∈ boardEdges n) (hne : f ≠ e)
    (live : ∀ x ∈ e, 0 < weight a (y x)) (h : mass a y f ≤ mass a y e) :
    energy a y + 1 ≤ energy a (shift y e f) := by
  obtain ⟨x,hx,hx'⟩ := fresh he hne
  have cmp (i : Fin n) :
      weight a (y i) ^ 2 + 2 * (weight a (y i) * bit e i) -
        2 * (weight a (y i) * bit f i) + (if i = x then 1 else 0)
          ≤ weight a (shift y e f i) ^ 2 := by
    by_cases hi : i=x
    · subst i
      simp [shift,bit,hx,hx',gain (live x hx)]
    · rw [ite_eq_right hi,add_zero,shift,add_sub_assoc (y i)]
      linarith [tangent a (y i) (bit e i-bit f i)]
  have sum := sum_le_sum (s:=univ) (fun i _ => cmp i)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_ite_eq',mem_univ,↓reduceIte] at sum
  unfold mass at h
  unfold energy
  linarith

end Degree
