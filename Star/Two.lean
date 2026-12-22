/- The two-step transfer of Malekshahian and Spiro, in the same game model. -/
import Star.TwoSide

open Finset Erdos778
namespace Star
variable {V : Type*} [DecidableEq V] {F H : Finset V}
    {u v x y a b c : V} {n : ℕ} {e d f : Sym2 V}

private def Respond (F : Finset V) (e d f : Sym2 V) : Prop :=
  Play true ((((board F).erase e).erase d).erase f) false
    (fun s => Cover F (insert e (insert f s)))

private theorem split_four (huv : u ≠ v) (hu : u ∉ H) (hv : v ∉ H)
    (he : e ∈ strip u v H) (hf : f ∈ strip u v H) (hd : d ∈ board H) :
    ((((board (insert u (insert v H))).erase e).erase s(u,v)).erase f).erase d =
      (board H).erase d ∪ ((strip u v H).erase e).erase f := by
  have disj : Disjoint (board H) (strip u v H) := no_strip hu hv
  rw [board_two huv hu hv,erase_right_comm (a:=e) (b:=s(u,v)),erase_insert]
  · rw [erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp disj he),
      erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp disj hf),
      erase_union_distrib]
    rw [erase_eq_of_notMem (show d ∉ ((strip u v H).erase e).erase f by
      intro h; exact disjoint_left.mp disj hd (erase_subset _ _ (erase_subset _ _ h)))]
  · simp [hu,hv]

private theorem complete (hn : 3 ≤ n) (h : AliceWinsStar n) (hc : H.card = n)
    (huv : u ≠ v) (hu : u ∉ H) (hv : v ∉ H)
    (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y)
    (re : ∃ p, (p = u ∨ p = v) ∧ e = s(p,x))
    (rf : ∃ q, (q = u ∨ q = v) ∧ f = s(q,y))
    (blue : d = s(u,v) ∨ d ∈ board H) :
    Respond (insert u (insert v H)) e d f := by
  obtain ⟨p,hp,rfl⟩ := re
  obtain ⟨q,hq,rfl⟩ := rf
  have he : s(p,x) ∈ strip u v H := pair_strip.mpr (Or.inl ⟨hp,hx⟩)
  have hf : s(q,y) ∈ strip u v H := pair_strip.mpr (Or.inl ⟨hq,hy⟩)
  have disj : Disjoint (board H) (strip u v H) := no_strip hu hv
  have avail : ∃ g ∈ board H, ∃ t, (d = s(u,v) ∧ t = g) ∨ (d = g ∧ t = s(u,v)) := by
    rcases blue with rfl | hd
    · exact ⟨s(x,y),mem_board.mpr ⟨hx,hy,hxy⟩,_,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨d,hd,_,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨g,hg,t,order⟩ := avail
  have ng : g ∉ strip u v H := disjoint_left.mp disj hg
  have ns : s(u,v) ∉ strip u v H := by simp [hu,hv]
  have gs : g ≠ s(u,v) := by rintro rfl; simp [hu] at hg
  unfold Respond
  have legal : t ∈ (((board (insert u (insert v H))).erase s(p,x)).erase d).erase s(q,y) := by
    rw [board_two huv hu hv]
    simp only [mem_erase,mem_union,mem_insert]
    grind
  apply Play.take legal
  have split : ((((board (insert u (insert v H))).erase s(p,x)).erase d).erase s(q,y)).erase t =
      (board H).erase g ∪ ((strip u v H).erase s(p,x)).erase s(q,y) := by
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact split_four huv hu hv he hf hg
    · rw [← split_four huv hu hv he hf hg]
      ext z
      simp only [mem_erase]
      grind
  rw [split]
  apply Play.merge (copy_after_edge hn h hc hg) (two_side huv hu hv hp hq hx hy hxy)
    (disj.mono (erase_subset _ _) ((erase_subset _ _).trans (erase_subset _ _))) (Or.inl rfl)
  intro r s hr hs
  rw [← union_insert,← union_insert]
  exact cover_of_margin huv hu hv hr hs

private theorem arrange (hn : 3 ≤ n) (h : AliceWinsStar n) (hc : F.card = n+2)
    (hu : u ∈ F) (hv : v ∈ F) (huv : u ≠ v)
    (hx : x ∈ (F.erase u).erase v) (hy : y ∈ (F.erase u).erase v) (hxy : x ≠ y)
    (re : ∃ p, (p = u ∨ p = v) ∧ e = s(p,x))
    (rf : ∃ q, (q = u ∨ q = v) ∧ f = s(q,y))
    (blue : d = s(u,v) ∨ d ∈ board ((F.erase u).erase v)) :
    Respond F e d f := by
  have hv' := mem_erase.mpr ⟨huv.symm,hv⟩
  have card : ((F.erase u).erase v).card = n := by
    rw [card_erase_of_mem hv',card_erase_of_mem hu]
    omega
  have proof := complete hn h card huv (by simp) (by simp) hx hy hxy re rf blue
  rwa [insert_erase hv',insert_erase hu] at proof

private theorem avoid_four (hc : 5 ≤ F.card) (a b c y : V) :
    ∃ z ∈ F, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ y := by
  have h₁ := card_insert_le a ({b,c,y} : Finset V)
  have h₂ := card_insert_le b ({c,y} : Finset V)
  have h₃ := card_insert_le c ({y} : Finset V)
  have h₄ := card_singleton y
  have h : ¬ F ⊆ {a,b,c,y} := fun sub => by have := card_le_card sub; omega
  obtain ⟨z,hz,hz'⟩ := not_subset.mp h
  exact ⟨z,hz,by simpa only [mem_insert,mem_singleton,not_or] using hz'⟩

private theorem answer (hn : 3 ≤ n) (h : AliceWinsStar n) (hc : F.card = n+2)
    (ha : a ∈ F) (hb : b ∈ F) (hc' : c ∈ F) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : f ∈ ((board F).erase s(a,b)).erase s(a,c)) :
    Respond F s(a,b) s(a,c) f := by
  obtain ⟨h₁,hf⟩ := mem_erase.mp hf
  obtain ⟨h₂,hf⟩ := mem_erase.mp hf
  by_cases hit : b ∈ f
  · have hb' : ∃ y ∈ F, y ≠ b ∧ f = s(b,y) := by
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := endpoints hf
      rcases Sym2.mem_iff.mp hit with rfl | rfl
      · exact ⟨y,hy,hxy.symm,rfl⟩
      · exact ⟨x,hx,hxy,Sym2.eq_swap⟩
    obtain ⟨y,hy,hyb,rfl⟩ := hb'
    obtain ⟨z,hz,hza,hzb,hzc,hzy⟩ := avoid_four (by omega) a b c y (F:=F)
    have hay : a ≠ y := by rintro rfl; exact h₂ Sym2.eq_swap
    refine arrange hn h hc hb hz hzb.symm (x:=a) (y:=y) ?_ ?_ hay
      ⟨b,Or.inl rfl,Sym2.eq_swap⟩ ⟨b,Or.inl rfl,rfl⟩ (Or.inr ?_)
    all_goals simp only [mem_board,mem_erase]; grind
  by_cases hit' : a ∈ f ∨ c ∈ f
  · have h' : ∃ y ∈ (F.erase a).erase c, b ≠ y ∧
        ∃ q, (q = a ∨ q = c) ∧ f = s(q,y) := by
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := endpoints hf
      simp only [Sym2.mem_iff] at hit hit'
      rw [Ne,Sym2.eq_iff] at h₁
      by_cases hxc : x = a ∨ x = c
      · exact ⟨y,by simp only [mem_erase]; grind,by grind,x,hxc,rfl⟩
      · exact ⟨x,by simp only [mem_erase]; grind,by grind,y,by grind,Sym2.eq_swap⟩
    obtain ⟨y,hy,hyb,hy'⟩ := h'
    exact arrange hn h hc ha hc' hac (by simp [hb,hab.symm,hbc]) hy hyb
      ⟨a,Or.inl rfl,rfl⟩ hy' (Or.inl rfl)
  · obtain ⟨x,hx,y,hy,hxy,rfl⟩ := endpoints hf
    simp only [Sym2.mem_iff] at hit hit'
    refine arrange hn h hc hb hx (by grind) (x:=a) (y:=y) ?_ ?_ (by grind)
      ⟨b,Or.inl rfl,Sym2.eq_swap⟩ ⟨x,Or.inr rfl,rfl⟩ (Or.inr ?_)
    all_goals simp only [mem_board,mem_erase]; grind

theorem step_two (hn : 3 ≤ n) (h : AliceWinsStar n) : ¬ AliceWinsStar (n+2) := by
  apply not_first (by omega)
  let F := (univ : Finset (Fin (n+2)))
  have hc : F.card = n + 2 := by simp [F]
  change Play true (board F) true (Cover F)
  by_cases ne : (board F).Nonempty
  · apply Play.attack ne
    intro e he
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := endpoints he
    obtain ⟨c,hc',hca,hcb⟩ := fresh (by omega) ha hb hab
    have move : s(a,c) ∈ (board F).erase s(a,b) := by simp [ha,hc',hca.symm,hcb,hab]
    apply Play.take move
    have ne' : (((board F).erase s(a,b)).erase s(a,c)).Nonempty :=
      ⟨s(b,c),by simp [hb,hc',hcb.symm,hab.symm,hca,hcb]⟩
    apply Play.attack ne'
    exact fun _ hf => answer hn h hc ha hb hc' hab hca.symm hcb.symm hf
  · rw [not_nonempty_iff_eq_empty.mp ne]
    apply Play.done
    intro x hx
    exact ⟨x,hx,by simp [hc]⟩

end Star
