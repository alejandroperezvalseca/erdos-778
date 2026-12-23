/- The marked-cell construction on a copy of the complete graph in ℕ.
   The stronger peak pays for the last, possibly unpaired, spoke. -/
import Star.Gap.Full

open Finset Erdos778
namespace Star.Gap
variable {H F : Finset ℕ} {u a w y : ℕ} {Z : Cells} {e : Sym2 ℕ} {n : ℕ}

private def Limit (H : Finset ℕ) (s : Cells) : Prop :=
  (∀ i ∈ H, score s i ≤ 1) ∧ 2 * s.card ≤ H.card + 3

/-- Only one vertex in the core can occur on two outside cells.
    When this happens both cells are still available and are paired. -/
private theorem outside (he : e ∈ Z) (hc : Z.card ≤ H.card + 1)
    (odd : H.card % 4 = 3)
    (single : ∀ i ∈ H, i ≠ a → score Z i ≤ 1)
    (special : a ∈ H → a ∉ e ∧ score Z a ≤ 2) :
    Play true (Z.erase e) true (fun s => Limit H (insert e s)) := by
  by_cases ha : a ∈ H
  · obtain ⟨avoid,ca⟩ := special ha
    let P := (Z.erase e).filter (a ∈ ·)
    let Q := (Z.erase e) \ P
    have cp : P.card ≤ 2 := (score_mono (erase_subset _ Z) a).trans ca
    have hp : P ⊆ Z.erase e := filter_subset _ _
    have sep : Disjoint P Q := disjoint_sdiff_self_right
    have eq : P ∪ Q = Z.erase e := union_sdiff_of_subset hp
    have size := congrArg Finset.card eq
    rw [card_union_of_disjoint sep,card_erase_of_mem he] at size
    rw [← eq]
    apply Play.merge (Play.half P) (Play.half Q) sep (Or.inl rfl)
    rintro r s ⟨hr,nr⟩ ⟨hs,ns⟩
    constructor
    · intro i hi
      by_cases h : i = a
      · subst i
        have no : score s a = 0 := by
          apply score_zero
          intro z hz hav
          obtain ⟨hz',np⟩ := mem_sdiff.mp (hs hz)
          exact np (mem_filter.mpr ⟨hz',hav⟩)
        rw [score_insert_of_notMem avoid]
        have := score_le_card r a
        have := score_union r s a
        omega
      · have sub : r ∪ s ⊆ Z.erase e := by rw [← eq]; exact union_subset_union hr hs
        exact (score_mono (insert_subset_iff.mpr ⟨he,sub.trans (erase_subset _ _)⟩) i).trans
          (single _ hi h)
    · have := card_union_le r s
      have := card_insert_le e (r ∪ s)
      omega
  · apply (Play.half _).weaken
    rintro s hs ⟨_,cs⟩
    refine ⟨fun i hi => (score_mono (insert_subset_iff.mpr
      ⟨he,hs.trans (erase_subset _ _)⟩) i).trans
        (single i hi (by rintro rfl; contradiction)),?_⟩
    have := card_insert_le e s
    rw [card_erase_of_mem he] at cs
    omega

private theorem join (hu : u ∉ H) (hmain : Play true (board H) false (Raised H))
    (disj : Disjoint (board H) Z) (he : e ∈ Z)
    (side : Play true (Z.erase e) true (fun s => Limit H (insert e s))) :
    Play true ((board H ∪ Z).erase e) false
      (fun r => Cover (insert u H) (insert e r)) := by
  rw [erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp disj he)]
  apply Play.merge hmain side (disj.mono_right (erase_subset _ _)) (Or.inr rfl)
  rintro r s ⟨sub,v,hv,hbound,hstrong⟩ ⟨hs,hsize⟩
  rw [← union_insert]
  intro x hx
  refine ⟨v,mem_insert_of_mem hv,?_⟩
  rw [card_insert_of_notMem hu]
  have h₁ := score_union r (insert e s) x
  have h₂ := score_union r (insert e s) v
  have h₃ := hs v hv
  rcases mem_insert.mp hx with rfl | hx
  · have := score_out sub hu
    have := score_le_card (insert e s) x
    omega
  · have := hs x hx
    specialize hbound x hx
    omega

private theorem chooseEndpoint (ha : a ∈ F) (he : e ∈ insert s(a,w) (board F)) :
    ∃ u ∈ F, (u = a ∧ e = s(a,w)) ∨
      ∃ y ∈ F, u ≠ y ∧ y ≠ a ∧ e = s(u,y) := by
  rcases mem_insert.mp he with h | h
  · exact ⟨a,ha,Or.inl ⟨rfl,h⟩⟩
  obtain ⟨p,hp,q,hq,hpq,rfl⟩ := endpoints h
  by_cases hqa : q = a
  · subst q
    exact ⟨a,ha,Or.inr ⟨p,hp,hpq.symm,hpq,Sym2.eq_swap⟩⟩
  exact ⟨p,hp,Or.inr ⟨q,hq,hpq,hqa,rfl⟩⟩

theorem marked (hm : n % 4 = 3)
    (first : ∀ H : Finset ℕ, H.card = n → Play false (board H) false (Raised H))
    (hc : F.card = n+1) (ha : a ∈ F) (hw : w ∉ F) :
    Play true (insert s(a,w) (board F)) true (Cover F) := by
  apply Play.attack (insert_nonempty _ _)
  intro e he
  obtain ⟨u,hfu,form⟩ := chooseEndpoint ha he
  let H := F.erase u
  let Z := insert s(a,w) (spokes u H)
  have hu : u ∉ H := notMem_erase _ _
  have hw' : w ∉ H := fun h' => hw (erase_subset _ _ h')
  have hcard : H.card = n := by simp [H,card_erase_of_mem hfu,hc]
  have het : e ∈ Z := by
    rcases form with ⟨_,rfl⟩ | ⟨y,hy,huy,_,rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_spokes.mpr ⟨y,mem_erase.mpr ⟨huy.symm,hy⟩,rfl⟩)
  have disj : Disjoint (board H) Z :=
    disjoint_insert_right.mpr ⟨by simp [hw'],no_spokes hu⟩
  rw [show F = insert u H from (insert_erase hfu).symm,board_insert hu,← union_insert]
  apply join hu (first H hcard).allow disj het
  apply outside (a := a) het _ (by rwa [hcard])
  · intro i hi hia
    have hiw : i ≠ w := by rintro rfl; contradiction
    rw [show Z = _ from rfl,score_insert_of_notMem (show i ∉ s(a,w) by simp [hia,hiw])]
    exact score_one_spoke (Subset.refl _) (by rintro rfl; contradiction)
  · intro hi
    have hau : a ≠ u := by rintro rfl; contradiction
    have c := score_one_spoke (Subset.refl (spokes u H)) hau
    refine ⟨?_,(score_insert _ _ _).trans (by omega)⟩
    rcases form with ⟨h,_⟩ | ⟨y,_,_,hy,rfl⟩
    · exact (hau h.symm).elim
    · simp [hau,Ne.symm hy]
  · have hs := card_insert_le s(a,w) (spokes u H)
    rw [card_spokes] at hs
    exact hs

theorem transfer (hn : 7 ≤ n) (hm : n % 4 = 3)
    (first : ∀ H : Finset ℕ, H.card = n → Play false (board H) false (Raised H)) :
    ¬ AliceWinsStar (n+3) := by
  intro win
  let F := range (n+3)
  have hc : F.card = n+3 := card_range _
  have defn : Play true (board F) true (Cover F) := by
    apply remove_pair (n:=n+1) hc (by omega)
    intro H b v ch hb hv
    exact marked hm first ch hb hv
  have d := defn.normalize (fun _ _ h => cover_down h) (Subset.refl _)
  obtain ⟨r,b,he,hd,cover,_,w,hw,hpeak,_⟩ := d.duel
    (copy_first (by omega) win hc) (by decide)
  obtain ⟨x,hx,hxw⟩ := cover w hw
  have s (i) (hi : i ∈ F) : score r i + score b i + 1 = F.card := by
    rw [← score_add hd, he]
    exact board_degree hi
  have := s w hw
  have := s x hx
  specialize hpeak x hx
  omega

end Star.Gap
