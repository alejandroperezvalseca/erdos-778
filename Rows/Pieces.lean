/- The elementary moves on one or two columns. -/
import Rows.Layout

open Finset Star
namespace Rows
variable {E V : Type*} [DecidableEq E] [DecidableEq V] {p : V → ℤ}
  {X Y : Finset V} {b : ℤ} {c : Bool → ℤ} {x y : V} {P : Prop}

theorem one {e f : E} (h : e ≠ f) (Q : Finset E → Prop)
    (l : Q {e}) (r : Q {f}) : Play true {e,f} true Q := by
  apply Play.attack (by simp)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · rw [erase_insert (by simpa using h)]
    apply Play.take (mem_singleton_self _)
    rw [erase_singleton]
    exact .done (by simpa)
  · rw [erase_insert_of_ne h,erase_singleton]
    apply Play.take (x:=e) (by simp)
    rw [erase_insert (by simp)]
    exact .done (by simpa)

theorem two {e f g h : E} (hef : e ≠ f) (hgh : g ≠ h)
    (sep : Disjoint ({e,f} : Finset E) {g,h}) {Q : Finset E → Prop}
    (a : Q {e,g}) (b : Q {e,h}) (c : Q {f,g}) (d : Q {f,h}) :
    Play true ({e,f} ∪ {g,h}) true Q := by
  have p := one hef (fun s => s = {e} ∨ s = {f}) (Or.inl rfl) (Or.inr rfl)
  have q := one hgh (fun s => s = {g} ∨ s = {h}) (Or.inl rfl) (Or.inr rfl)
  apply Play.merge p q sep (Or.inl rfl)
  rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp only [singleton_union] <;> assumption

theorem single (x : V) :
    grid {x} = ({(true,x),(false,x)} : Marks V) := by
  ext ⟨i,y⟩
  cases i <;> simp

theorem vertical (hu : p x ≤ b) (hl : P → p x ≤ -b) :
    Job p {x} b P false true (fun _ => 1) := by
  unfold Job
  rw [single]
  apply one (by simp)
  all_goals
    refine ⟨by simp,?_,0,by omega,by omega,?_,?_⟩
    · simp [level,filter_singleton,hu]
    · intro i
      cases i <;> simp [shift,filter_singleton]
    · intro h
      exact ⟨x,by simp,by simpa [level,filter_singleton] using hl (h.resolve_right (by omega))⟩

theorem vertical_first (x : V) (i : Bool) (hu : p x ≤ b) (hl : P → p x ≤ -b) :
    Job p {x} b P false false (fun j => if j = i then -1 else 1) := by
  unfold Job
  rw [single]
  apply Play.take (x:=(i,x)) (by cases i <;> simp)
  have he : ({(true,x),(false,x)} : Marks V).erase (i,x) = {(!i,x)} := by
    ext ⟨j,y⟩
    cases i <;> cases j <;> simp
  rw [he]
  apply Play.attack (by simp)
  intro w hw
  obtain rfl := mem_singleton.mp hw
  rw [erase_singleton]
  apply Play.done
  rw [insert_empty_eq]
  refine ⟨by simp,?_,0,by omega,by omega,?_,?_⟩
  · simp [level,filter_singleton,hu]
  · intro j
    cases i <;> cases j <;> simp [shift,filter_singleton]
  · intro h
    exact ⟨x,by simp,by simpa [level,filter_singleton] using hl (h.resolve_right (by omega))⟩

theorem vacant (p : V → ℤ) (b : ℤ) : Job p ∅ b False false true (fun _ => 0) := by
  unfold Job
  rw [show grid (∅ : Finset V) = ∅ by simp [grid]]
  apply Play.done
  exact ⟨by simp,by simp,0,by omega,by omega,by simp [shift],by simp⟩

private theorem rectangle {A : Marks V} (hne : x ≠ y)
    (hs : A ⊆ grid {x,y}) (hr : ∀ i, shift {x,y} A i ≤ 0)
    (sum : level p A x + level p A y = p x + p y)
    (hx : level p A x = p x - 2 ∨ level p A x = p x ∨ level p A x = p x + 2)
    (safe : p x + p y ≤ 0 ∨ p x ≤ b-2 ∧ p y ≤ b-2)
    (low : P → (p x ≤ -b ∧ p y ≤ 2-b) ∨ (p y ≤ -b ∧ p x ≤ 2-b)) :
    Result p {x,y} b P false (fun _ => 0) A := by
  refine ⟨hs,?_,0,by omega,by omega,hr,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · by_cases h : level p A z ≤ b
      · exact Or.inl h
      · exact Or.inr ⟨y,by simp,by omega⟩
    · by_cases h : level p A z ≤ b
      · exact Or.inl h
      · exact Or.inr ⟨x,by simp,by omega⟩
  · intro h
    have := low (h.resolve_right (by omega))
    by_cases q : level p A x ≤ -b
    · exact ⟨x,by simp,by omega⟩
    · exact ⟨y,by simp,by omega⟩

theorem horizontal (hne : x ≠ y)
    (safe : p x + p y ≤ 0 ∨ p x ≤ b-2 ∧ p y ≤ b-2)
    (low : P → (p x ≤ -b ∧ p y ≤ 2-b) ∨ (p y ≤ -b ∧ p x ≤ 2-b)) :
    Job p {x,y} b P false true (fun _ => 0) := by
  have hg : grid {x,y} = ({(true,x),(true,y)} : Marks V) ∪ {(false,x),(false,y)} := by
    ext ⟨i,z⟩
    cases i <;> simp
  unfold Job
  rw [hg]
  apply two (by simp [hne]) (by simp [hne]) (by simp)
  all_goals
    apply rectangle hne _ _ _ _ safe low
    · simp [insert_subset_iff]
    · intro i
      cases i <;> simp [shift,filter_insert,filter_singleton,hne]
    · simp [level,filter_insert,filter_singleton,hne,Ne.symm hne] <;> omega
    · simp [level,filter_insert,filter_singleton,Ne.symm hne] <;> omega
end Rows
