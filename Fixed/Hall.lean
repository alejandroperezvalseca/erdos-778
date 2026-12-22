/- Extreme choices of signs and the obstruction supplied by Hall's theorem. -/
import Fixed.Sizes

open Finset
namespace Fixed.Table
variable {n p : ℕ} (T : Table n p)

/-- A choice giving +1 to row i if possible. -/
def fav (i : V n) (k : Fin p) : Bool := if i ∈ T.plus k true then true else false

theorem fav_active {i : V n} {k : Fin p} (h : k ∈ T.mask i) : i ∈ T.plus k (T.fav i k) := by
  simp only [mem_mask,support,mem_union] at h
  unfold fav
  split_ifs with a
  · exact a
  · exact h.resolve_left a

def Cand (i : V n) : Sub n :=
  univ.filter fun j => j ≠ i ∧ T.d j = T.d i ∧ ∀ k ∈ T.mask i, j ∉ T.plus k (T.fav i k)

@[simp] theorem mem_Cand {i j : V n} : j ∈ T.Cand i ↔
    j ≠ i ∧ T.d j = T.d i ∧ ∀ k ∈ T.mask i, j ∉ T.plus k (T.fav i k) := by
  simp [Cand]

theorem forced {i : V n} (w : T.Wins) (pos : 0 < T.d i) (mx : ∀ j, T.d j ≤ T.d i)
    {f : Fin p → Bool} (hf : ∀ k ∈ T.mask i, f k = T.fav i k) :
    ∃ j ∈ T.Cand i, ∀ k, j ∉ T.plus k (f k) := by
  have eq : T.gains i f = T.d i := by
    unfold gains d
    congr 1
    ext k
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · exact fun h => mem_mask.mpr (T.plus_subset _ _ h)
    · exact fun h => by rw [hf k h]; exact T.fav_active h
  obtain ⟨j,hj⟩ := w f i
  unfold diff at hj
  have hm := mx j
  have zero : T.gains j f = 0 := by omega
  have bad : ∀ k, j ∉ T.plus k (f k) := by
    intro k hk
    have hpos : 0 < T.gains j f := card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
    omega
  refine ⟨j,(T.mem_Cand).mpr ⟨?_,by omega,?_⟩,bad⟩
  · intro h
    subst j
    omega
  · intro k hk
    rw [←hf k hk]
    exact bad k

theorem hall_failure {i : V n} (w : T.Wins) (pos : 0 < T.d i) (mx : ∀ j, T.d j ≤ T.d i) :
    ∃ S : Finset ↥(T.Cand i), (S.biUnion fun j => T.mask j.val \ T.mask i).card < S.card := by
  classical
  by_contra! h
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun j : ↥(T.Cand i) => T.mask j.val \ T.mask i)).mp h
  let f k := if hg : ∃ j, g j = k then T.fav hg.choose.val k else T.fav i k
  have hf : ∀ k ∈ T.mask i, f k = T.fav i k := by
    intro k hk
    have hn : ¬∃ j, g j = k := by
      rintro ⟨j,rfl⟩
      exact (mem_sdiff.mp (mem j)).2 hk
    exact dite_eq_right hn
  obtain ⟨j,hj,bad⟩ := T.forced w pos mx hf
  let a : ↥(T.Cand i) := ⟨j,hj⟩
  have hg : ∃ j, g j = g a := ⟨a,rfl⟩
  have ha : hg.choose = a := inj hg.choose_spec
  apply bad (g a)
  unfold f
  rw [dite_eq_left hg,ha]
  exact T.fav_active (mem_sdiff.mp (mem a)).1

/-- Two rows of equal size cannot be opposites. Inspect the column of their common edge. -/
theorem extra {i j : V n} (hj : j ∈ T.Cand i) : ¬ T.mask j ⊆ T.mask i := by
  obtain ⟨hne,heq,hd⟩ := T.mem_Cand.mp hj
  intro sub
  have eq := eq_of_subset_of_card_le sub (le_of_eq heq.symm)
  obtain ⟨k,hk⟩ : ∃ k, both (T.l k) i j + both (T.r k) i j ≠ 0 := by
    by_contra! hn
    have := T.covers i j hne.symm
    simp [hn] at this
  have same : i ∈ T.support k ↔ j ∈ T.support k := by rw [← mem_mask,← mem_mask,eq]
  have no : i ∈ T.support k → j ∉ T.plus k (T.fav i k) := fun h => hd k (mem_mask.mpr h)
  have hc := T.col_bound k i j hne.symm
  simp only [both,support,plus,↓reduceIte,Bool.false_eq_true,mem_union,mem_sdiff] at same hc hk
  by_cases a : i ∈ T.l k <;> by_cases b : i ∈ T.r k <;>
    by_cases c : j ∈ T.l k <;> by_cases e : j ∈ T.r k <;>
    simp [fav,support,plus,a,b,c,e] at same hc hk no

structure Obstruction (i : V n) where
  Q : Sub n
  U : Sub p
  candidates : Q ⊆ T.Cand i
  union : ∀ j ∈ Q, T.mask j ⊆ T.mask i ∪ U
  free : Disjoint U (T.mask i)
  lt : U.card < Q.card
  two : 2 ≤ Q.card

theorem obstruction {i : V n} (w : T.Wins) (pos : 0 < T.d i) (mx : ∀ j, T.d j ≤ T.d i) :
    Nonempty (T.Obstruction i) := by
  obtain ⟨S,hS⟩ := T.hall_failure w pos mx
  let Q : Sub n := S.image Subtype.val
  let U := S.biUnion fun j => T.mask j.val \ T.mask i
  have lt : U.card < Q.card := by
    unfold Q
    rw [card_image_of_injective _ Subtype.val_injective]
    exact hS
  have hQ : Q ⊆ T.Cand i := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact a.property
  have cover : ∀ j ∈ Q, T.mask j ⊆ T.mask i ∪ U := by
    intro j hj k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    by_cases h : k ∈ T.mask i
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨hk,h⟩⟩)
  refine ⟨⟨Q,U,hQ,cover,?_,lt,?_⟩⟩
  · apply disjoint_left.mpr
    intro k hk
    obtain ⟨a,_,h⟩ := mem_biUnion.mp hk
    exact (mem_sdiff.mp h).2
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Q.card by omega)
    by_contra! hh
    have empty : U = ∅ := card_eq_zero.mp (by omega)
    apply T.extra (hQ hj)
    simpa [empty] using cover j hj

end Fixed.Table
