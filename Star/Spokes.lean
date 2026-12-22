/- Pairing the edges joining two removed vertices to the surviving board. -/
import Star.Board

open Finset
namespace Star
variable {V : Type*} [DecidableEq V]
  {H X : Finset V} {u v x y a b : V} {A B : Edges V} {e : Sym2 V}

def spokes (u : V) (X : Finset V) : Edges V := X.image fun x => s(u,x)
def strip (u v : V) (X : Finset V) : Edges V := spokes u X ∪ spokes v X

theorem mem_spokes : e ∈ spokes u X ↔ ∃ z ∈ X, s(u,z) = e := mem_image

@[simp] theorem pair_spokes :
    s(x,y) ∈ spokes u X ↔ (x = u ∧ y ∈ X) ∨ (y = u ∧ x ∈ X) := by
  rw [mem_spokes]
  simp only [Sym2.eq_iff]
  grind

@[simp] theorem pair_strip :
    s(x,y) ∈ strip u v X ↔ ((x = u ∨ x = v) ∧ y ∈ X) ∨ ((y = u ∨ y = v) ∧ x ∈ X) := by
  simp only [strip,mem_union,pair_spokes]
  grind

theorem card_spokes (u : V) (X : Finset V) : (spokes u X).card = X.card := by
  apply card_image_of_injective
  intro x y he
  change s(u,x) = s(u,y) at he
  rw [Sym2.eq_iff] at he
  grind

theorem spokes_insert (u x : V) (X : Finset V) :
    spokes u (insert x X) = insert s(u,x) (spokes u X) := by
  simp only [spokes, image_insert]

theorem board_insert (hu : u ∉ H) :
    board (insert u H) = board H ∪ spokes u H := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_board,mem_union,mem_insert,pair_spokes]
    grind

theorem board_two (huv : u ≠ v) (hu : u ∉ H) (hv : v ∉ H) :
    board (insert u (insert v H)) = insert s(u,v) (board H ∪ strip u v H) := by
  rw [board_insert (show u ∉ insert v H by simp [huv,hu]),board_insert hv,
    spokes_insert,union_insert,strip,union_assoc,union_comm (spokes v H)]

theorem no_spokes (hu : u ∉ H) : Disjoint (board H) (spokes u X) := by
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨z,_,rfl⟩ := mem_spokes.mp he'
  exact hu (mem_board.mp he).1

theorem no_strip (hu : u ∉ H) (hv : v ∉ H) : Disjoint (board H) (strip u v X) :=
  disjoint_union_right.mpr ⟨no_spokes hu,no_spokes hv⟩

theorem strip_ends (hs : e ∈ strip u v X) :
    ∃ p, (p = u ∨ p = v) ∧ ∃ q ∈ X, e = s(p,q) := by
  rcases mem_union.mp hs with h | h
  · obtain ⟨z,hz,rfl⟩ := mem_spokes.mp h
    exact ⟨u,Or.inl rfl,z,hz,rfl⟩
  · obtain ⟨z,hz,rfl⟩ := mem_spokes.mp h
    exact ⟨v,Or.inr rfl,z,hz,rfl⟩

theorem score_separate (sub : A ⊆ strip u v X)
    (hu : x ≠ u) (hv : x ≠ v) (hx : x ∉ X) : score A x = 0 := by
  apply score_zero
  intro e he
  obtain ⟨p,hp,q,hq,rfl⟩ := strip_ends (sub he)
  rw [Sym2.mem_iff]
  grind

theorem score_one_spoke (sub : A ⊆ spokes u X) (h : x ≠ u) : score A x ≤ 1 := by
  have ha : A.filter (x ∈ ·) ⊆ {s(u,x)} := by
    intro e he
    obtain ⟨ha,hx⟩ := mem_filter.mp he
    obtain ⟨y,_,rfl⟩ := mem_spokes.mp (sub ha)
    rcases Sym2.mem_iff.mp hx with e | e
    · contradiction
    · subst y; simp
  simpa only [score,card_singleton] using card_le_card ha

theorem score_two_ends (hne : x ≠ y) (absent : s(x,y) ∉ A) :
    score A x + score A y ≤ A.card := by
  have hd : Disjoint (A.filter (x ∈ ·)) (A.filter (y ∈ ·)) := by
    apply disjoint_left.mpr
    intro e hx hy
    obtain ⟨ha,hx⟩ := mem_filter.mp hx
    have hy := (mem_filter.mp hy).2
    have he : e = s(x,y) := by
      induction e using Sym2.inductionOn with
      | _ p q =>
        simp only [Sym2.eq_iff, Sym2.mem_iff] at hx hy ⊢
        grind
    exact absent (he ▸ ha)
  rw [score,score,← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

/-- The extra contribution of paired spokes is at most one per column. -/
def Paired (u v : V) (X : Finset V) (s : Edges V) : Prop :=
  s ⊆ strip u v X ∧ s.card ≤ X.card ∧ ∀ x ∈ X, score s x ≤ 1

theorem pair_columns (hu : u ∉ X) (hv : v ∉ X) :
    Play true (strip u v X) true (Paired u v X) := by
  induction X using Finset.induction_on with
  | empty =>
    have : strip u v ∅ = ∅ := by simp [strip,spokes]
    rw [this]
    exact .done (by simp [Paired])
  | @insert x X hx ih =>
    simp only [mem_insert,not_or] at hu hv
    let C : Edges V := {s(u,x),s(v,x)}
    have put : strip u v (insert x X) = strip u v X ∪ C := by
      rw [strip,spokes_insert,spokes_insert]
      ext e
      simp only [strip,C,mem_insert,mem_union,mem_singleton]
      grind
    have sep : Disjoint (strip u v X) C := by
      rw [disjoint_iff_ne]
      intro e he f hf eq
      subst f
      simp only [C,mem_insert,mem_singleton] at hf
      rcases hf with rfl | rfl <;> simp [hx,(Ne.symm hu.1),(Ne.symm hv.1)] at he
    rw [put]
    apply Play.merge (ih hu.2 hv.2) (Play.half C) sep (Or.inl rfl)
    rintro a b ⟨ha,na,hsa⟩ ⟨hb,nb⟩
    have cn : C.card ≤ 2 := by
      simpa only [card_singleton, Nat.reduceAdd] using
        (card_insert_le s(u,x) ({s(v,x)} : Edges V))
    have bs : b.card ≤ 1 := by omega
    refine ⟨by rw [put]; exact union_subset_union ha hb,?_,?_⟩
    · rw [card_insert_of_notMem hx]
      have := card_union_le a b
      omega
    intro y hy
    have bound := score_union a b y
    rcases mem_insert.mp hy with rfl | hy
    · have h₁ := score_separate ha (Ne.symm hu.1) (Ne.symm hv.1) hx
      have h₂ := score_le_card b y
      omega
    · have h₁ := hsa _ hy
      have h₂ : score b y = 0 := by
        apply score_zero
        intro e he
        have h := hb he
        simp only [C,mem_insert,mem_singleton] at h
        rcases h with rfl | rfl <;> rw [Sym2.mem_iff] <;> grind
      omega

end Star
