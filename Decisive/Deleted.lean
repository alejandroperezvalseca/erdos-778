/- The conditional value after deleting a nonempty matching. -/
import Decisive.Value

open Finset Erdos778 Star
namespace Decisive
variable {n : ℕ} {U A B M : Edges (Fin n)} {t u : Bool} {v w : ℝ}
    {h : Sym2 (Fin n) → ℝ} {e : Sym2 (Fin n)}

lemma lead_opposite (eq : A ∪ B = U) (hd : Disjoint A B) (x : Fin n) :
    lead U B x = -lead U A x := by
  unfold lead
  rw [← eq,score_add hd,Nat.cast_add]
  linarith

theorem Bound.compatible (hn : 2 ≤ n) (lb : Bound U t h v) (ub : Bound U u (-h) (-w))
    (ht : t ≠ u) : v ≤ w := by
  obtain ⟨A,B,eq,hd,⟨x,hx⟩,⟨y,hy⟩⟩ := Play.duel lb ub ht
  by_cases ne : x = y
  · subst y
    have hex : ∃ z : Fin n, x ≠ z := by
      by_cases h : x.val = 0
      · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp at this; omega⟩
      · exact ⟨⟨0,by omega⟩,by intro he; have := congrArg Fin.val he; simp at this; omega⟩
    obtain ⟨z,hz⟩ := hex
    specialize hy z hz
    rw [lead_opposite eq hd,lead_opposite eq hd,Pi.neg_apply] at hy
    linarith only [hx z hz,hy]
  · specialize hy x (Ne.symm ne)
    rw [lead_opposite eq hd,lead_opposite eq hd,Pi.neg_apply,Sym2.eq_swap] at hy
    linarith only [hx y ne,hy]

theorem Exact.unique (hn : 2 ≤ n) (a : Exact U h v) (b : Exact U h w) :
    v = w := by
  exact le_antisymm (a.1.compatible hn b.2 (by decide)) (b.1.compatible hn a.2 (by decide))

lemma low_deleted (hn : 3 ≤ n) (w : AliceWinsStar n)
    (sub : M ⊆ boardEdges n) (hm : M.Nonempty) (t : Bool) :
    Play false (boardEdges n \ M) t Low := by
  have hh : Play false (boardEdges n \ M) t Low := by
    obtain ⟨e,he⟩ := hm
    have hw : Play true ((boardEdges n).erase e) true (Peak univ) := by
      have hb := sub he
      rw [← board_univ] at hb ⊢
      exact copy_after_edge hn w (by simp) hb
    have hw' : Play true ((boardEdges n).erase e) true Low := by
      apply hw.weaken
      rintro A _ ⟨_,x,_,hx,hh,_⟩
      simp only [mem_univ,forall_const,card_univ,Fintype.card_fin] at hx hh
      exact ⟨x,hx,hh⟩
    have sm : boardEdges n \ M ⊆ (boardEdges n).erase e := by
      intro f hf
      obtain ⟨hf,hnf⟩ := mem_sdiff.mp hf
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,hf⟩
    have hboth : Play true ((boardEdges n).erase e) t Low := by
      cases t
      · exact Play.skip rfl hw'
      · exact hw'
    exact hboth.normalize (fun _ _ h l => l.down h) sm
  exact hh

lemma lead_deleted (sub : M ⊆ boardEdges n) (x : Fin n) :
    lead (boardEdges n) A x = lead (boardEdges n \ M) A x + score M x := by
  have eq := score_add (A:=boardEdges n \ M) (B:=M) sdiff_disjoint x
  rw [sdiff_union_of_subset sub] at eq
  unfold lead
  rw [eq,Nat.cast_add]
  linarith

lemma bound_deleted (hn : 3 ≤ n) (w : AliceWinsStar n)
    (sub : M ⊆ boardEdges n) (hm : M.Nonempty) (t : Bool)
    (hb : ∀ i j, i ≠ j → (score M i : ℝ) + score M j ≤ 2 + h s(i,j)) :
    Bound (boardEdges n \ M) t h 0 := by
  apply (low_deleted hn w sub hm t).weaken
  intro A _ l
  obtain ⟨x,hx⟩ := low_lead l
  refine ⟨x, fun y hy => ?_⟩
  specialize hx y
  rw [lead_deleted sub,lead_deleted sub] at hx
  linarith only [hx, hb x y hy]

/-- At every covered vertex the degree of the deleted set is one.
    This more general hypothesis also works directly with pair bonuses. -/
theorem deleted (hn : 3 ≤ n) (w : AliceWinsStar n)
    (sub : M ⊆ boardEdges n) (hm : M.Nonempty)
    (hb : ∀ i j, i ≠ j → (score M i : ℝ) + score M j + |h s(i,j)| ≤ 2) :
    Exact (boardEdges n \ M) h 0 ∧ Exact (boardEdges n \ M) (-h) 0 := by
  have pos (t : Bool) : Bound (boardEdges n \ M) t h 0 := by
    apply bound_deleted hn w sub hm
    intro i j hij
    linarith only [hb i j hij,neg_le_abs (h s(i,j))]
  have neg (t : Bool) : Bound (boardEdges n \ M) t (-h) 0 := by
    apply bound_deleted hn w sub hm
    intro i j hij
    rw [Pi.neg_apply]
    linarith only [hb i j hij,le_abs_self (h s(i,j))]
  exact ⟨⟨pos false,by simpa using neg true⟩,⟨neg false,by simpa using pos true⟩⟩

end Decisive
