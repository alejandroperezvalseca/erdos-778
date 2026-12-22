/- Restoring the closed column and playing the remaining edges without passes. -/
import Rows.Follow
import Rows.Interleave

open Finset Star Erdos778
namespace Rows
variable {m : ℕ} {p : Fin m → ℤ} {b : ℤ} {A : Marks (Fin m)} {t extra : Bool}

/-- Every prospective maximum has a compensating vertex in the interior. -/
def Clears (p : Fin m → ℤ) (A : Marks (Fin m)) : Prop :=
  (∀ x, ∃ y, level p A x + level p A y ≤ 0) ∧
  ∀ i, ∃ y, 1 + shift univ A i + level p A y ≤ 0

private theorem clear {P : Prop} {c : Bool → ℤ}
    (h : Result p univ b P extra c A) (hp : P) (hc : ∀ i, c i ≤ b-1) :
    Clears p A := by
  obtain ⟨_,hx,k,hk,_,hr,hl⟩ := h
  obtain ⟨y,_,hy⟩ := hl (Or.inl hp)
  constructor
  · intro x
    rcases hx x (mem_univ _) with small | ⟨z,_,hz⟩
    · exact ⟨y,by omega⟩
    · exact ⟨z,hz⟩
  · intro i
    exact ⟨y,by have := hc i; have := hr i; omega⟩

private theorem frozen (hp : Profile p b) (x : Fin m) (i : Bool) :
    Result p {x} b (p x = -b) false (fun j => if j = i then 1 else -1) {(i,x)} := by
  refine ⟨by simp,?_,0,by omega,by omega,?_,?_⟩
  · have := (hp.band.2 x).2.1
    simp [level,filter_singleton,this]
  · intro j
    cases i <;> cases j <;> simp [shift,filter_singleton]
  · intro h
    have := h.resolve_right (by omega)
    exact ⟨x,by simp,by simp [level,filter_singleton,this]⟩

private theorem restore (hp : Profile p b) (x : Fin m) (i : Bool)
    (h : Result p (univ.erase x) b (p x ≠ -b) extra (cap b i) A) :
    Clears p (insert (i,x) A) := by
  have g := Result.join (by simp : Disjoint (univ.erase x) {x}) h (frozen hp x i)
  rw [union_singleton,insert_erase (mem_univ x),union_singleton] at g
  apply clear g (by exact or_iff_not_imp_left.mpr not_not.mp)
  intro j
  unfold cap
  split <;> omega

/-- All endgames needed for a single intervention. The internal board starts
blue, so the turn on the rows is determined by the size of that board. -/
theorem endgames {E : Type*} [DecidableEq E] {f : Bool × Fin m → E}
    {Q : Finset E → Prop} (hp : Profile p b) (hf : Function.Injective f)
    (down : ∀ A B, A ⊆ B → Q B → Q A)
    (suff : ∀ A, Clears p A → Q (A.image f)) :
    Ready f (next false (boardEdges m).card) univ 1 Q := by
  let turn := next false (boardEdges m).card
  constructor
  · have h := free hp turn
    apply Play.normalize (b:=true) _ down (Subset.refl _)
    apply Play.rename hf h
    exact fun A _ ha => suff A (clear ha trivial (fun _ => le_rfl))
  · intro x _ i
    have h : Job p (univ.erase x) b (p x ≠ -b) true turn (cap b i) := by
      unfold turn next
      rw [board_parity hp.size]
      by_cases hm : m % 4 < 2
      · simp only [ite_eq_left hm, ite_true]
        exact (first_row hp x i hm).relax id (fun _ => le_rfl) (fun _ => rfl)
      · rw [ite_eq_right hm]
        exact follow_row hp x i hm
    change Play false ((grid (univ.erase x)).image f) turn (fun A => Q (insert (f (i,x)) A))
    apply Play.normalize (b:=true) _ _ (Subset.refl _)
    · apply Play.rename hf h
      intro A _ ha
      simpa only [image_insert] using suff _ (restore hp x i ha)
    · exact fun A B sub => down _ _ (insert_subset_insert _ sub)

end Rows
