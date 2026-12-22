/- The ordinary record and the instant of activation. A countdown in
   natural numbers excludes overshooting the activation threshold. -/
import Centers.Energy

open Finset Erdos778 Star Degree
noncomputable section
namespace Centers

structure Record (n : ℕ) where
  t : Fin n → ℝ
  u : Fin n → ℝ

variable {n : ℕ} {e f : Sym2 (Fin n)} {Z : Finset (Fin n)}
    {L d : ℝ} {a : Record n} {b : Fin n → ℝ} {i : Fin n}

namespace Record

def blank (n : ℕ) : Record n := ⟨fun _ => 0, fun _ => 0⟩

def active (d : ℝ) (a : Record n) : Finset (Fin n) :=
  univ.filter (fun i => a.t i = d)

def change (d : ℝ) (a : Record n) (b : Fin n → ℝ) : Record n :=
  ⟨outChange (active d a) a.t b, rowChange (active d a) a.u b⟩

def legal (d : ℝ) (a : Record n) : Prop :=
  ∀ i, (∃ k : ℕ, a.t i + k = d) ∧ (a.t i ≠ d → a.u i = 0)

def unitSteps (b : Fin n → ℝ) : Prop := ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1

@[simp] theorem mem_active : i ∈ active d a ↔ a.t i = d := by simp [active]

theorem blank_legal (d n : ℕ) : legal d (blank n) := by
  intro i
  exact ⟨⟨d,by simp [blank]⟩,fun _ => rfl⟩

theorem blank_active (hd : 0 < d) (n : ℕ) : active d (blank n) = ∅ := by
  ext i
  simp [blank,hd.ne]

theorem bit_step (f : Sym2 (Fin n)) : unitSteps (bit f) := by
  intro i
  by_cases h : i ∈ f <;> simp [bit,h]

theorem minus_step (e : Sym2 (Fin n)) : unitSteps (fun i => -bit e i) := by
  intro i
  by_cases h : i ∈ e <;> simp [bit,h]

theorem legal.le (h : legal d a) (i : Fin n) : a.t i ≤ d := by
  obtain ⟨k,hk⟩ := (h i).1
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem legal.change (h : legal d a) (hb : unitSteps b) :
    legal d (Record.change d a b) := by
  intro i
  by_cases hx : i ∈ active d a
  · have eq := mem_active.mp hx
    simp only [Record.change,outChange,ite_eq_left hx,eq,ne_eq,not_true_eq_false,
      false_implies, and_true]
    exact ⟨0,by simp⟩
  have ne := mt mem_active.mpr hx
  obtain ⟨⟨k,hk⟩,hu⟩ := h i
  simp only [Record.change,outChange,rowChange,ite_eq_right hx,hu ne,
    implies_true, and_true]
  cases k with
  | zero => simp [ne] at hk
  | succ k =>
    push_cast at hk
    rcases hb i with h|h|h
    · exact ⟨k+2,by push_cast; linarith⟩
    · exact ⟨k+1,by push_cast; linarith⟩
    · exact ⟨k,by linarith⟩

theorem active_le (d : ℝ) (a : Record n) (b : Fin n → ℝ) :
    active d a ⊆ active d (change d a b) := by
  intro i hi
  rw [mem_active]
  simpa only [change,outChange,ite_eq_left hi] using (mem_active.mp hi : a.t i = d)

theorem active_reply (h : legal d a) (e : Sym2 (Fin n)) :
    active d (change d a (fun i => -bit e i)) = active d a := by
  apply Subset.antisymm _ (active_le _ _ _)
  intro i hi
  by_contra hn
  have lt := lt_of_le_of_ne (h.le i) (mt mem_active.mpr hn)
  rw [mem_active] at hi
  simp only [change,outChange,ite_eq_right hn] at hi
  have nn : 0 ≤ bit e i := by unfold bit; split <;> norm_num
  linarith

theorem pair (h : legal d a) (e f : Sym2 (Fin n)) :
    change d (change d a (fun i => -bit e i)) (bit f) =
    change d a (fun i => bit f i - bit e i) := by
  let a' := change d a (fun i => -bit e i)
  have he : active d a' = active d a := active_reply h e
  change change d a' (bit f) = _
  rw [change,he]
  simp only [a',change]
  congr 1 <;> funext i <;> by_cases hi : i ∈ active d a <;>
    simp [outChange,rowChange,hi] <;> ring

theorem score_change (d : ℝ) (a : Record n) (b : Fin n → ℝ) (i : Fin n) :
    (change d a b).t i + (change d a b).u i = a.t i + a.u i + b i := by
  simp only [change,outChange,rowChange]
  split <;> ring

theorem active_cost (hd : 0 < d) (hL : 0 ≤ L) (a : Record n) :
    ((active d a).card : ℝ) * d^2 ≤ bank L a.t a.u := by
  let p := fun i => (max (a.t i) 0)^2 + L*(max (a.u i) 0)^2
  have sub : ∑ i ∈ active d a, p i ≤ ∑ i, p i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => by unfold p; positivity)
  have sm : ∑ _i ∈ active d a, d^2 ≤ ∑ i ∈ active d a, p i := by
    apply sum_le_sum
    intro i hi
    simp only [p,mem_active.mp hi,max_eq_left hd.le]
    exact le_add_of_nonneg_right (by positivity)
  rw [sum_const,nsmul_eq_mul] at sm
  exact sm.trans sub

end Record
end Centers
