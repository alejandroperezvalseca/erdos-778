/-
Recover a first-player strategy in the original game from the bound
on the second player's edge set. This also expresses the stronger
conclusion without the auxiliary board, scores or turn convention.
-/
import Star.Gap.All

open Finset Erdos778
open scoped Classical
namespace Star.Gap

variable {n : ℕ} {R B : Edges (Fin n)}

/-- Pull a strategy on the image of a board back to its original labels. -/
theorem pull {α β : Type*} [DecidableEq α] [DecidableEq β] {U : Finset α}
    {f : α → β} {t : Bool} {P : Finset β → Prop} (hf : Function.Injective f)
    (h : Play false (U.image f) t P) :
    Play false U t (fun A => P (A.image f)) := by
  generalize eq : U.image f = W at h
  induction h generalizing U with
  | done hp =>
    have : U = ∅ := by simpa using eq
    subst U
    exact .done (by simpa using hp)
  | @attack A p ne steps ih =>
    subst A
    apply Play.attack (by simpa using ne)
    intro x hx
    simpa only [image_insert] using
      ih (f x) (mem_image_of_mem f hx) (image_erase hf U x)
  | @take A p x hx step ih =>
    subst A
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact .take hz (ih (image_erase hf U z))
  | skip h => contradiction

private abbrev left (R B : Edges (Fin n)) := boardEdges n \ (R ∪ B)

private theorem realize {P : Edges (Fin n) → Prop} {W : Edges (Fin n) → Edges (Fin n) → Prop}
    (last : ∀ {r b}, r ∪ b = boardEdges n → Disjoint r b → P b → W r b)
    (fuel : ℕ) (turn : Bool) (hr : R ⊆ boardEdges n) (hb : B ⊆ boardEdges n)
    (hd : Disjoint R B) (hf : (left R B).card ≤ fuel)
    (h : Play false (left R B) (!turn) (fun S => P (B ∪ S))) :
    FirstWins n 1 1 W fuel turn R B := by
  induction fuel generalizing R B turn with
  | zero =>
    have h0 : left R B = ∅ := card_eq_zero.mp (by omega)
    have he : R ∪ B = boardEdges n :=
      Subset.antisymm (union_subset hr hb) (sdiff_eq_empty_iff_subset.mp h0)
    obtain ⟨A,ha,hA⟩ := h.one_result
    have e : A = ∅ := by simpa [h0] using ha
    exact last he hd (by simpa [e] using hA)
  | succ k ih =>
    rw [FirstWins,show boardEdges n \ (R ∪ B) = left R B from rfl]
    by_cases h0 : left R B = ∅
    · simp only [h0,↓reduceIte]
      have he : R ∪ B = boardEdges n :=
        Subset.antisymm (union_subset hr hb) (sdiff_eq_empty_iff_subset.mp h0)
      obtain ⟨A,ha,hA⟩ := h.one_result
      have e : A = ∅ := by simpa [h0] using ha
      exact last he hd (by simpa [e] using hA)
    have ne := nonempty_iff_ne_empty.mpr h0
    have one : min 1 (left R B).card = 1 := min_eq_left (card_pos.mpr ne)
    cases turn with
    | true =>
      simp only [h0,↓reduceIte,one]
      obtain ⟨e,he,step⟩ : ∃ e ∈ left R B, Play false ((left R B).erase e) true
          (fun S => P (B ∪ S)) := by
        generalize left R B = F at h h0 ⊢
        cases h with
        | done => contradiction
        | take he s => exact ⟨_,he,s⟩
        | skip h => contradiction
      obtain ⟨he',hn⟩ := mem_sdiff.mp he
      simp only [mem_union,not_or] at hn
      have cut : left (R ∪ {e}) B = (left R B).erase e := by
        simp only [left,union_singleton,insert_union,sdiff_insert]
      exact ⟨{e},singleton_subset_iff.mpr he,rfl,ih false
        (union_subset hr (singleton_subset_iff.mpr he')) hb
        (disjoint_union_left.mpr ⟨hd,disjoint_singleton_left.mpr hn.2⟩)
        (by rw [cut,card_erase_of_mem he]; omega) (by rwa [cut])⟩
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
        simpa only [Bool.not_true,union_singleton,insert_union,union_insert] using g e he

theorem to_first {P : Edges (Fin n) → Prop} {W : Edges (Fin n) → Edges (Fin n) → Prop}
    (last : ∀ {r b}, r ∪ b = boardEdges n → Disjoint r b → P b → W r b)
    (h : Play false (boardEdges n) false P) : BiasedFirstWins n 1 1 W := by
  apply realize last (boardEdges n).card true (empty_subset _) (empty_subset _) (by simp)
    (by simp [left])
  simpa [left] using h

private theorem certificate (hn : 4 ≤ n) (a : AliceWinsStar n) :
    Play false (boardEdges n) false
      (fun B => Raised (range n) (B.image (Sym2.map Fin.val))) := by
  have hc : (range n).card = n := card_range n
  have onNat : Play false (board (range n)) false (Raised (range n)) := by
    have p := copy_first (by omega) a hc
    by_cases hm : n % 4 = 3
    · exact strong (by omega) (by omega) p
    · apply p.weaken
      rintro s _ ⟨sub,w,hw,hall,_,bound⟩
      exact ⟨sub,w,hw,hall,bound (by omega)⟩
  have eq : (boardEdges n).image (Sym2.map Fin.val) = board (range n) := by
    rw [← board_univ]
    apply image_board Fin.val_injective
    · exact fun x _ => mem_range.mpr x.isLt
    · exact fun x hx => ⟨⟨x,mem_range.mp hx⟩,mem_univ _,rfl⟩
  apply pull (lift_edges Fin.val_injective)
  rwa [eq]

private theorem at_end (he : R ∪ B = boardEdges n) (hd : Disjoint R B)
    (h : Raised (range n) (B.image (Sym2.map Fin.val))) :
    (graphOf B).maxDegree < (graphOf R).maxDegree ∧
    n + 2 ≤ 2 * (graphOf R).maxDegree := by
  obtain ⟨_,w,hw,all,limit⟩ := h
  let v : Fin n := ⟨w,mem_range.mp hw⟩
  have : Nonempty (Fin n) := ⟨v⟩
  have sr : R ⊆ boardEdges n := he ▸ subset_union_left
  have sb : B ⊆ boardEdges n := he ▸ subset_union_right
  obtain ⟨y,hy⟩ := (graphOf B).exists_maximal_degree_vertex
  have hr := (graphOf R).degree_le_maxDegree v
  have hv : score (B.image (Sym2.map Fin.val)) w = score B v :=
    image_score Fin.val_injective B v
  specialize all y.val (mem_range.mpr y.isLt)
  rw [card_range,hv,image_score Fin.val_injective] at all
  rw [card_range,hv] at limit
  rw [hy,← score_graphOf sb y]
  rw [← score_graphOf sr v] at hr
  have := score_partition he hd v
  omega

theorem raise_strategy (hn : 4 ≤ n) (a : AliceWinsStar n) :
    BiasedFirstWins n 1 1 fun R B =>
      (graphOf B).maxDegree < (graphOf R).maxDegree ∧
      n + 2 ≤ 2 * (graphOf R).maxDegree :=
  to_first at_end (certificate hn a)

end Star.Gap
