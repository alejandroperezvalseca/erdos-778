/- A first-player strategy on H and a new vertex outside H. -/
import Star.Copy
import Star.Spokes

open Finset Erdos778
namespace Star
variable {V : Type*} [DecidableEq V]
  {H F : Finset V} {u a w y : V} {Z : Edges V} {e : Sym2 V} {n : ℕ}

private def Small (H : Finset V) (s : Edges V) : Prop :=
  (∀ x ∈ H, score s x ≤ 1) ∧
  (2 * s.card ≤ H.card + 2 ∨ (H.card % 4 ≠ 3 ∧ 2 * s.card ≤ H.card + 3))

private theorem attach (hu : u ∉ H) (hmain : Play true (board H) false (Peak H))
    (disj : Disjoint (board H) Z) (he : e ∈ Z)
    (side : Play true (Z.erase e) true (fun s => Small H (insert e s))) :
    Play true ((board H ∪ Z).erase e) false
      (fun r => Cover (insert u H) (insert e r)) := by
  rw [erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp disj he)]
  apply Play.merge hmain side (disj.mono_right (erase_subset _ _)) (Or.inr rfl)
  rintro r s ⟨sub,v,hv,hbound,hweak,hstrong⟩ ⟨hs,hsize⟩
  rw [← union_insert]
  intro x hx
  refine ⟨v,mem_insert_of_mem hv,?_⟩
  rw [card_insert_of_notMem hu]
  have h₁ := score_union r (insert e s) x
  have h₂ := score_union r (insert e s) v
  have h₃ := hs v hv
  rcases mem_insert.mp hx with rfl | hx
  · have h₄ := score_out sub hu
    have h₅ := score_le_card (insert e s) x
    rcases hsize with h | ⟨h,h'⟩
    · omega
    · specialize hstrong h
      omega
  · have h₄ := hs x hx
    specialize hbound x hx
    omega

private theorem thin (he : e ∈ Z)
    (hdeg : ∀ x ∈ H, score Z x ≤ 1)
    (hc : Z.card ≤ H.card ∨ (H.card % 4 ≠ 3 ∧ Z.card ≤ H.card + 1)) :
    Play true (Z.erase e) true (fun s => Small H (insert e s)) := by
  apply (Play.half _).weaken
  rintro s hs ⟨_,hc'⟩
  refine ⟨fun x hx => le_trans (score_mono (insert_subset_iff.mpr
    ⟨he,hs.trans (erase_subset _ _)⟩) x) (hdeg x hx),?_⟩
  have := card_insert_le e s
  rw [card_erase_of_mem he] at hc'
  have := card_pos.mpr (show Z.Nonempty from ⟨e,he⟩)
  omega

/-- The extra cell at a surviving vertex a is paired with the spoke ua. -/
private theorem with_ticket (hu : u ∉ H) (hw : w ∉ H) (ha : a ∈ H)
    (hy : y ∈ H) (hya : y ≠ a) (hm : H.card % 4 ≠ 3) :
    Play true ((insert s(a,w) (spokes u H)).erase s(u,y)) true
      (fun s => Small H (insert s(u,y) s)) := by
  let S := spokes u (H.erase a)
  let C : Edges V := {s(a,w),s(u,a)}
  have hua : u ≠ a := by rintro rfl; contradiction
  have hy' : s(u,y) ∈ S := mem_spokes.mpr ⟨y,mem_erase.mpr ⟨hya,hy⟩,rfl⟩
  have disj : Disjoint S C := by
    apply disjoint_left.mpr
    intro e he he'
    simp only [C,mem_insert,mem_singleton] at he'
    rcases he' with rfl | rfl <;> simp only [S,pair_spokes,mem_erase] at he <;> grind
  have eq : insert s(a,w) (spokes u H) = S ∪ C := by
    have t : spokes u H = insert s(u,a) S := by
      rw [show S = spokes u (H.erase a) from rfl,← spokes_insert,insert_erase ha]
    rw [t]
    ext e
    simp only [C,mem_insert,mem_union,mem_singleton]
    grind
  rw [eq,erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp disj hy')]
  apply Play.merge (Play.half _) (Play.half _) (disj.mono_left (erase_subset _ _)) (Or.inl rfl)
  rintro r t ⟨hr,nr⟩ ⟨ht,nt⟩
  rw [← insert_union]
  have sr : insert s(u,y) r ⊆ S := insert_subset_iff.mpr ⟨hy',hr.trans (erase_subset _ _)⟩
  have cn : C.card ≤ 2 := by
    simpa only [card_singleton,Nat.reduceAdd] using
      card_insert_le s(a,w) ({s(u,a)} : Edges V)
  have nt' : t.card ≤ 1 := by omega
  refine ⟨?_,Or.inr ⟨hm,?_⟩⟩
  · intro x hx
    have hs := score_union (insert s(u,y) r) t x
    have hxu : x ≠ u := by rintro rfl; contradiction
    by_cases hxa : x = a
    · subst x
      have hz : score (insert s(u,y) r) a = 0 := by
        apply score_zero
        intro z hz
        obtain ⟨b,hb,rfl⟩ := mem_spokes.mp (sr hz)
        rw [Sym2.mem_iff]
        simp only [mem_erase] at hb
        grind
      have := score_le_card t a
      omega
    · have hz : score t x = 0 := by
        apply score_zero
        intro z hz
        have h := ht hz
        simp only [C,mem_insert,mem_singleton] at h
        rcases h with rfl | rfl <;> rw [Sym2.mem_iff] <;> grind
      have := score_one_spoke sr hxu
      omega
  · have sc : S.card = H.card - 1 := by rw [show S = _ from rfl,card_spokes,card_erase_of_mem ha]
    rw [card_erase_of_mem hy',sc] at nr
    have spos := card_pos.mpr (show S.Nonempty from ⟨_,hy'⟩)
    have h₁ := card_insert_le s(u,y) r
    have h₂ := card_union_le (insert s(u,y) r) t
    omega

/-- The one-step transfer for the star game. -/
theorem step_one (hn : 3 ≤ n) (h : AliceWinsStar n) (hc : F.card = n + 1) :
    Play true (board F) true (Cover F) := by
  by_cases ne : (board F).Nonempty
  · apply Play.attack ne
    intro e he
    obtain ⟨u,hfu,v,hfv,huv,rfl⟩ := endpoints he
    let H := F.erase u
    have hu : u ∉ H := notMem_erase _ _
    have hv : v ∈ H := mem_erase.mpr ⟨huv.symm,hfv⟩
    have hcard : H.card = n := by simp [H,card_erase_of_mem hfu,hc]
    have e : s(u,v) ∈ spokes u H := mem_spokes.mpr ⟨v,hv,rfl⟩
    rw [show F = insert u H from (insert_erase hfu).symm,board_insert hu]
    refine attach hu (copy_first hn h hcard).allow (no_spokes hu) e
      (thin e ?_ (Or.inl (card_spokes u H).le))
    intro x hx
    exact score_one_spoke (Subset.refl _) (by rintro rfl; contradiction)
  · rw [not_nonempty_iff_eq_empty.mp ne]
    apply Play.done
    intro x hx
    exact ⟨x,hx,by simp [hc]⟩

private theorem pick_center (ha : a ∈ F) (he : e ∈ insert s(a,w) (board F)) :
    ∃ u ∈ F, (u = a ∧ e = s(a,w)) ∨
      ∃ y ∈ F, u ≠ y ∧ y ≠ a ∧ e = s(u,y) := by
  rcases mem_insert.mp he with h | h
  · exact ⟨a,ha,Or.inl ⟨rfl,h⟩⟩
  obtain ⟨p,hp,q,hq,hpq,rfl⟩ := endpoints h
  by_cases hqa : q = a
  · subst q
    exact ⟨a,ha,Or.inr ⟨p,hp,hpq.symm,hpq,Sym2.eq_swap⟩⟩
  exact ⟨p,hp,Or.inr ⟨q,hq,hpq,hqa,rfl⟩⟩

/-- A strict win on n vertices suffices against one additional vertex and a
    single extra cell on the larger board, except possibly in class 3 mod 4. -/
theorem step_ticket (hn : 3 ≤ n) (hm : n % 4 ≠ 3) (h : AliceWinsStar n)
    (hc : F.card = n + 1) (ha : a ∈ F) (hw : w ∉ F) :
    Play true (insert s(a,w) (board F)) true (Cover F) := by
  apply Play.attack (insert_nonempty _ _)
  intro e he
  obtain ⟨u,hfu,form⟩ := pick_center ha he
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
  refine attach hu (copy_first hn h hcard).allow disj het ?_
  by_cases hua : u = a
  · have hz : insert s(a,w) (spokes u H) = spokes u (insert w H) := by simp [spokes_insert,hua]
    refine thin het ?_ (Or.inr ⟨by rwa [hcard],?_⟩)
    · rw [hz]
      exact fun _ hx => score_one_spoke (Subset.refl _) (by rintro rfl; contradiction)
    · rw [hz,card_spokes]
      exact card_insert_le _ _
  · rcases form with ⟨eq,_⟩ | ⟨y,hy,huy,hya,rfl⟩
    · contradiction
    exact with_ticket hu hw' (mem_erase.mpr ⟨Ne.symm hua,ha⟩)
      (mem_erase.mpr ⟨huy.symm,hy⟩) hya (by rwa [hcard])

end Star
