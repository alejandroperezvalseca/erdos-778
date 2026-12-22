/- Compare the stopping rule with the original star game.
Once the support limit is void they are equivalent. -/
import Levels.Early

open Finset Erdos778
open scoped Classical
namespace Levels
open Star

variable {n t : ℕ} {R B U : Edges (Fin n)} {turn : Bool}

private def lead (A : Edges (Fin n)) := ∃ k, separates k A

private theorem terminal (he : R ∪ B = boardEdges n) (hd : Disjoint R B) (h : lead R) :
    (graphOf B).maxDegree < (graphOf R).maxDegree := by
  obtain ⟨k,⟨x,hx⟩,small⟩ := h
  have : Nonempty (Fin n) := ⟨x⟩
  have sr : R ⊆ boardEdges n := he ▸ subset_union_left
  have sb : B ⊆ boardEdges n := he ▸ subset_union_right
  obtain ⟨y,hy⟩ := (graphOf B).exists_maximal_degree_vertex
  have hh := (graphOf R).degree_le_maxDegree x
  rw [←score_graphOf sr x] at hh
  rw [hy,←score_graphOf sb y]
  have := small y
  have := score_partition he hd y
  omega

private abbrev left (R B : Edges (Fin n)) := boardEdges n \ (R ∪ B)

private theorem realize (fuel : ℕ) (turn : Bool)
    (hr : R ⊆ boardEdges n) (hb : B ⊆ boardEdges n) (hd : Disjoint R B)
    (hf : (left R B).card ≤ fuel)
    (h : Play false (left R B) (!turn) (fun S => lead (R ∪ (left R B \ S)))) :
    FirstWins n 1 1 (fun r b => (graphOf b).maxDegree < (graphOf r).maxDegree) fuel turn R B := by
  induction fuel generalizing R B turn with
  | zero =>
    have h0 : left R B = ∅ := card_eq_zero.mp (by omega)
    have he : R ∪ B = boardEdges n :=
      Subset.antisymm (union_subset hr hb) (sdiff_eq_empty_iff_subset.mp h0)
    obtain ⟨A,_,ha⟩ := h.one_result
    exact terminal he hd (by simpa only [h0,empty_sdiff,union_empty] using ha)
  | succ k ih =>
    rw [FirstWins]
    rw [show boardEdges n \ (R ∪ B) = left R B from rfl]
    by_cases h0 : left R B = ∅
    · simp only [h0,↓reduceIte]
      have he : R ∪ B = boardEdges n :=
        Subset.antisymm (union_subset hr hb) (sdiff_eq_empty_iff_subset.mp h0)
      obtain ⟨A,_,ha⟩ := h.one_result
      exact terminal he hd (by simpa only [h0,empty_sdiff,union_empty] using ha)
    have ne := nonempty_iff_ne_empty.mpr h0
    have one : min 1 (left R B).card = 1 := min_eq_left (card_pos.mpr ne)
    cases turn with
    | true =>
      simp only [h0,↓reduceIte,one]
      obtain ⟨e,he,step⟩ : ∃ e ∈ left R B, Play false ((left R B).erase e) true
          (fun S => lead (R ∪ (left R B \ S))) := by
        generalize left R B = F at h h0 ⊢
        cases h with
        | done => contradiction
        | take he s => exact ⟨_,he,s⟩
        | skip h => contradiction
      obtain ⟨he',hn⟩ := mem_sdiff.mp he
      simp only [mem_union,not_or] at hn
      have cut : left (R ∪ {e}) B = (left R B).erase e := by
        simp only [left,union_singleton,insert_union,sdiff_insert]
      refine ⟨{e},singleton_subset_iff.mpr he,rfl,ih false
        (union_subset hr (singleton_subset_iff.mpr he')) hb
        (disjoint_union_left.mpr ⟨hd,disjoint_singleton_left.mpr hn.2⟩)
        (by rw [cut,card_erase_of_mem he]; omega) ?_⟩
      rw [cut]
      apply step.weaken
      intro A ha hl
      have no : e ∉ A := fun h => notMem_erase _ _ (ha h)
      have eq : R ∪ {e} ∪ ((left R B).erase e \ A) = R ∪ (left R B \ A) := by
        ext z
        simp only [mem_union,mem_singleton,mem_sdiff,mem_erase]
        grind
      rwa [eq]
    | false =>
      simp only [h0,Bool.false_eq_true,↓reduceIte,one]
      intro S hs hs'
      obtain ⟨e,rfl⟩ := card_eq_one.mp hs'
      have he := singleton_subset_iff.mp hs
      obtain ⟨he',hn⟩ := mem_sdiff.mp he
      simp only [mem_union,not_or] at hn
      have cut : left R (B ∪ {e}) = (left R B).erase e := by
        simp only [left,union_singleton,union_insert,sdiff_insert]
      apply ih true hr (union_subset hb (singleton_subset_iff.mpr he'))
        (disjoint_union_right.mpr ⟨hd,disjoint_singleton_right.mpr hn.1⟩)
        (by rw [cut,card_erase_of_mem he]; omega)
      rw [cut]
      generalize left R B = F at h he ⊢
      cases h with
      | done => simp at he
      | attack _ g =>
        apply (g e he).weaken
        intro A _ hA
        have eq : F.erase e \ A = F \ insert e A := by
          ext z
          simp only [mem_sdiff,mem_erase,mem_insert]
          grind
        rwa [eq]

theorem wins (h : Early t n) : AliceWinsStar n := by
  have p := follow (P:=lead) h (Subset.refl _) (by
    intro U R turn k D _ _ _ a
    exact a.weaken fun _ _ hs => ⟨k,hs⟩)
  apply realize (boardEdges n).card true (empty_subset _) (empty_subset _) (by simp)
    (by simp [left])
  simpa only [left,union_empty,sdiff_empty,Bool.not_true] using p

private theorem defer (hn : n ≤ 2*t) (hr : R ⊆ boardEdges n) (hu : U ⊆ boardEdges n)
    (h : Play false U turn (fun S => lead (R ∪ (U \ S)))) : Choose n t U R turn := by
  induction U using Finset.strongInductionOn generalizing R turn with
  | _ U ih =>
    by_cases he : U = ∅
    · subst U
      obtain ⟨S,_,k,hk⟩ := h.one_result
      refine Choose.settle (D:=univ) (k:=k) (by simpa) (by rwa [board_univ]) (.done ?_)
      simpa only [empty_sdiff] using hk
    cases h with
    | done => contradiction
    | @take _ _ e he' step =>
      apply Choose.red he'
      apply ih _ (erase_ssubset he') (insert_subset_iff.mpr ⟨hu he',hr⟩)
        ((erase_subset _ _).trans hu)
      apply step.weaken
      intro A ha hl
      have no : e ∉ A := fun h => notMem_erase _ _ (ha h)
      have eq : insert e R ∪ (U.erase e \ A) = R ∪ (U \ A) := by
        ext z
        simp only [mem_insert,mem_sdiff,mem_union,mem_erase]
        grind
      rwa [eq]
    | attack ne g =>
      apply Choose.blue ne
      intro e he'
      apply ih _ (erase_ssubset he') hr ((erase_subset _ _).trans hu)
      apply (g e he').weaken
      intro A _ hl
      have eq : U.erase e \ A = U \ insert e A := by
        ext z
        simp only [mem_sdiff,mem_erase,mem_insert]
        grind
      rwa [eq]
    | skip h => contradiction

theorem unrestricted (hn : 3 ≤ n) (ht : n ≤ 2*t) :
    Early t n ↔ AliceWinsStar n := by
  refine ⟨wins,fun h => ?_⟩
  apply defer ht (empty_subset _) (Subset.refl _)
  apply (first_strategy n hn h false).weaken
  rintro B hb ⟨_,x,hx,high,_⟩
  rw [empty_union]
  have he := sdiff_union_of_subset hb
  have hp := score_partition he sdiff_disjoint
  refine ⟨score (boardEdges n \ B) x,⟨x,le_rfl⟩,?_⟩
  intro y
  have hxy := high y (mem_univ _)
  simp only [card_univ,Fintype.card_fin] at hxy
  have := hp x
  have := hp y
  omega

end Levels
