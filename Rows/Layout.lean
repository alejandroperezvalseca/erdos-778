/- Splitting the two rows into independent blocks of columns. -/
import Rows.Core
import Mathlib.Data.Finset.Prod

open Finset Star
namespace Rows
variable {V : Type*} [DecidableEq V] {p : V → ℤ}
  {X Y : Finset V} {b : ℤ} {c d : Bool → ℤ} {i : Bool} {x : V} {P Q : Prop}
  {extra more a t : Bool}

abbrev Marks (V : Type*) := Finset (Bool × V)

def grid (X : Finset V) : Marks V := univ ×ˢ X

omit [DecidableEq V] in
@[simp] theorem grid_mem {e : Bool × V} : e ∈ grid X ↔ e.2 ∈ X := by simp [grid]

/-- A row's change in red minus blue on the block X. -/
def shift (X : Finset V) (A : Marks V) (i : Bool) : ℤ :=
  2 * (#(A.filter (·.1 = i)) : ℤ) - X.card

/-- Final difference in a column in this block. -/
def level (p : V → ℤ) (A : Marks V) (x : V) : ℤ :=
  p x + 2 * (#(A.filter (·.2 = x)) : ℤ) - 2

/-- The extra mode allows a row to exceed its cap by k if a witness
column simultaneously improves its negative extreme by at least k. -/
def Result (p : V → ℤ) (X : Finset V) (b : ℤ) (P : Prop) (extra : Bool)
    (c : Bool → ℤ) (A : Marks V) : Prop :=
  A ⊆ grid X ∧
  (∀ x ∈ X, level p A x ≤ b ∨ ∃ y ∈ X, level p A x + level p A y ≤ 0) ∧
  ∃ k : ℤ, 0 ≤ k ∧ (0 < k → extra = true) ∧ (∀ i, shift X A i ≤ c i + k) ∧
    (P ∨ 0 < k → ∃ y ∈ X, level p A y ≤ -b-k)

/-- A job is played with optional passes for the defender. -/
def Job (p : V → ℤ) (X : Finset V) (b : ℤ) (P : Prop) (extra t : Bool)
    (c : Bool → ℤ) : Prop := Play true (grid X) t (Result p X b P extra c)

omit [DecidableEq V] in
theorem grid_sep (s : Disjoint X Y) : Disjoint (grid X) (grid Y) :=
  disjoint_left.mpr fun _ h h' => disjoint_left.mp s (grid_mem.mp h) (grid_mem.mp h')

theorem grid_both (X Y : Finset V) : grid (X ∪ Y) = grid X ∪ grid Y := by
  ext
  simp

theorem shift_add {A B : Marks V} (s : Disjoint X Y) (ha : A ⊆ grid X)
    (hb : B ⊆ grid Y) (i : Bool) :
    shift (X ∪ Y) (A ∪ B) i = shift X A i + shift Y B i := by
  have hd := (grid_sep s).mono ha hb
  unfold shift
  rw [card_union_of_disjoint s,filter_union,
    card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
  omega

theorem level_left {A B : Marks V} (s : Disjoint X Y)
    (hb : B ⊆ grid Y) (hx : x ∈ X) :
    level p (A ∪ B) x = level p A x := by
  have he : B.filter (·.2 = x) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e he h
    exact disjoint_left.mp s hx (h ▸ grid_mem.mp (hb he))
  simp only [level,filter_union,he,union_empty]

theorem level_right {A B : Marks V} (s : Disjoint X Y)
    (ha : A ⊆ grid X) (hy : x ∈ Y) :
    level p (A ∪ B) x = level p B x := by
  rw [union_comm]
  exact level_left s.symm ha hy

theorem Result.join {A B : Marks V} (s : Disjoint X Y)
    (h : Result p X b P extra c A) (h' : Result p Y b Q false d B) :
    Result p (X ∪ Y) b (P ∨ Q) extra (fun i => c i + d i) (A ∪ B) := by
  obtain ⟨ha,hx,k,hk,hk',hr,hl⟩ := h
  obtain ⟨hb,hy,l,hl₀,hl',hr',hl''⟩ := h'
  have lz : l = 0 := by
    by_contra hl
    have := hl' (by omega)
    contradiction
  subst l
  refine ⟨by rw [grid_both]; exact union_subset_union ha hb,?_,k,hk,hk',?_,?_⟩
  · intro x h
    rcases mem_union.mp h with h | h
    · rw [level_left s hb h]
      rcases hx x h with hu | ⟨y,hyy,hxy⟩
      · exact Or.inl hu
      · exact Or.inr ⟨y,mem_union_left _ hyy,by rwa [level_left s hb hyy]⟩
    · rw [level_right s ha h]
      rcases hy x h with hu | ⟨y,hyy,hxy⟩
      · exact Or.inl hu
      · exact Or.inr ⟨y,mem_union_right _ hyy,by rwa [level_right s ha hyy]⟩
  · intro j
    rw [shift_add s ha hb]
    dsimp only
    have := hr j
    have := hr' j
    omega
  · intro has
    by_cases q : P ∨ 0 < k
    · obtain ⟨y,hm,hw⟩ := hl q
      exact ⟨y,mem_union_left _ hm,by rwa [level_left s hb hm]⟩
    · obtain ⟨y,hm,hw⟩ := hl'' (by
        rcases has with (h|h)|h
        · exact (q (Or.inl h)).elim
        · exact Or.inl h
        · exact (q (Or.inr h)).elim)
      refine ⟨y,mem_union_right _ hm,?_⟩
      rw [level_right s ha hm]
      push Not at q
      omega

theorem Job.join (s : Disjoint X Y) (h : Job p X b P extra t c)
    (h' : Job p Y b Q false true d) :
    Job p (X ∪ Y) b (P ∨ Q) extra t (fun i => c i + d i) := by
  unfold Job at *
  rw [grid_both]
  simpa only [Bool.and_true] using
    (Play.merge h h' (grid_sep s) (Or.inr rfl)
      (R:=Result p (X ∪ Y) b (P ∨ Q) extra (fun i => c i + d i))
      (fun _ _ h h' => Result.join s h h'))

theorem Job.relax (h : Job p X b P extra t c) (hp : Q → P)
    (hl : ∀ i, c i ≤ d i) (he : extra = true → more = true) :
    Job p X b Q more t d := by
  apply Play.weaken h
  rintro A _ ⟨ha,hx,k,hk,hm,hr,hw⟩
  refine ⟨ha,hx,k,hk,fun h => he (hm h),fun i => ?_,fun h => hw (h.imp_left hp)⟩
  exact le_trans (hr i) (by have := hl i; omega)

theorem Job.start (h : Job p X b P extra true c) (t : Bool) :
    Job p X b P extra t c := by
  cases t
  · exact Play.skip rfl h
  · exact h

end Rows
