/- Extreme values with an extra comparison of their multiplicities. -/
import Star.Board

open Finset
open scoped Classical

namespace Rows

variable {V : Type*} [Fintype V] {p q : V → ℤ}

/-- A strict advantage at the largest absolute level. -/
def Ahead (p : V → ℤ) : Prop :=
  ∃ b : ℤ, 0 < b ∧ (∀ x, -b ≤ p x) ∧
    #{x | p x ≤ -b} < #{x | b ≤ p x}

/-- Either the advantage or the exceptional perfectly balanced outcome. -/
def Target (p : V → ℤ) : Prop := Ahead p ∨ ∀ x, p x = 0

/-- There is a nonzero negative extreme with at least as many occurrences
as the opposite extreme, and every entry is between them. -/
def Good (p : V → ℤ) : Prop :=
  ∃ b : ℤ, 0 < b ∧ (∃ x, p x = -b) ∧ (∀ x, -b ≤ p x ∧ p x ≤ b) ∧
    #{x | p x = b} ≤ #{x | p x = -b}

theorem ahead_pos (h : Ahead p) : ∃ x, 0 < p x := by
  obtain ⟨b,hb,_,hc⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  exact ⟨x,hb.trans_le (mem_filter.mp hx).2⟩

theorem no_negative (h : ∀ x, 0 ≤ p x) (h' : ∃ x, 0 < p x) : Ahead p := by
  obtain ⟨x,hx⟩ := h'
  refine ⟨p x,hx,fun y => by have := h y; omega,?_⟩
  have he : univ.filter (fun y => p y ≤ -p x) = (∅ : Finset V) := by
    ext y
    have := h y
    simp
    omega
  rw [he,card_empty]
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩

theorem target_up (h : Target p) (h' : ∀ x, p x ≤ q x) : Target q := by
  rcases h with ⟨b,hb,hl,hc⟩ | he
  · left
    refine ⟨b,hb,fun x => (hl x).trans (h' x),?_⟩
    refine lt_of_le_of_lt (card_le_card ?_) (lt_of_lt_of_le hc (card_le_card ?_))
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(h' x).trans (mem_filter.mp hx).2⟩
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hx).2 (h' x)⟩
  · have hq : ∀ x, 0 ≤ q x := fun x => (he x).symm.le.trans (h' x)
    by_cases hz : ∀ x, q x = 0
    · exact Or.inr hz
    push Not at hz
    obtain ⟨x,hx⟩ := hz
    exact Or.inl (no_negative hq ⟨x,lt_of_le_of_ne (hq x) (Ne.symm hx)⟩)

theorem opposed (h : Target p) (k : Target (-p)) : ∀ x, p x = 0 := by
  rcases h with ⟨b,hb,hl,hc⟩ | he
  · rcases k with ⟨c,_,hu,hc'⟩ | he
    · exfalso
      simp only [Pi.neg_apply,neg_le_neg_iff,le_neg] at hu hc'
      obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
      obtain ⟨y,hy⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc')
      have hxy := (mem_filter.mp hx).2
      have hyx := (mem_filter.mp hy).2
      have : b = c := by have := hl y; have := hu x; omega
      subst c
      omega
    · simpa using he
  · exact he

theorem good_of_not [Nonempty V] (h : ¬ Target p) : Good p := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ p univ_nonempty
  have neg : p x < 0 := by
    by_contra! hne
    refine h ?_
    have hpos : ∀ y, 0 ≤ p y := fun y => hne.trans (hx y (mem_univ _))
    by_cases hz : ∀ y, p y = 0
    · exact Or.inr hz
    push Not at hz
    obtain ⟨y,hy⟩ := hz
    exact Or.inl (no_negative hpos ⟨y,lt_of_le_of_ne (hpos y) (Ne.symm hy)⟩)
  let b := -p x
  have hb : 0 < b := by unfold b; omega
  have hl : ∀ y, -b ≤ p y := by simpa [b] using hx
  have hu : ∀ y, p y ≤ b := by
    intro y
    by_contra! hy
    refine h (Or.inl ⟨p y,by omega,fun z => by have := hl z; omega,?_⟩)
    have he : univ.filter (fun z => p z ≤ -p y) = (∅ : Finset V) := by
      ext z
      have := hl z
      simp
      omega
    rw [he,card_empty]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  refine ⟨b,hb,⟨x,by simp [b]⟩,fun y => ⟨hl y,hu y⟩,?_⟩
  by_contra! bad
  refine h (Or.inl ⟨b,hb,hl,?_⟩)
  have he : univ.filter (fun z => p z ≤ -b) = ({z | p z = -b} : Finset V) := by
    ext z
    simp only [mem_filter,mem_univ,true_and]
    have := hl z
    omega
  rw [he]
  refine lt_of_lt_of_le bad (card_le_card ?_)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,ge_of_eq (mem_filter.mp hx).2⟩

end Rows
