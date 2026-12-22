/- Remove a pair of vertices and use one surviving spoke as a move. -/
import Star.Center

open Finset Erdos778
namespace Star
variable {V : Type*} [DecidableEq V]
  {F H : Finset V} {u v b : V} {A : Edges V} {n : ℕ}

theorem fresh (hc : 3 ≤ F.card) (hu : u ∈ F) (hv : v ∈ F) (huv : u ≠ v) :
    ∃ b ∈ F, b ≠ u ∧ b ≠ v := by
  have ne : ((F.erase u).erase v).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_erase.mpr ⟨huv.symm,hv⟩),
      card_erase_of_mem hu]
    omega
  obtain ⟨b,hb⟩ := ne
  simp only [mem_erase] at hb
  exact ⟨b,hb.2.2,hb.2.1,hb.1⟩

theorem cover_pair (huv : u ≠ v) (hu : u ∉ H) (hv : v ∉ H)
    (pair : score A u + score A v ≤ H.card + 1)
    (rest : ∀ x ∈ H, ∃ y ∈ H, score A x + score A y ≤ H.card + 1) :
    Cover (insert u (insert v H)) A := by
  intro x hx
  rw [card_insert_of_notMem (show u ∉ insert v H by simp [huv,hu]),
    card_insert_of_notMem hv]
  simp only [mem_insert] at hx
  rcases hx with rfl | rfl | hx
  · exact ⟨v,by simp,by omega⟩
  · exact ⟨u,by simp,by omega⟩
  · obtain ⟨y,hy,hxy⟩ := rest x hx
    exact ⟨y,by simp [hy],by omega⟩

theorem strip_erase (hb : b ∈ H) (u v : V) :
    strip u v H = insert s(u,b) (insert s(v,b) (strip u v (H.erase b))) := by
  have h₁ : spokes u H = insert s(u,b) (spokes u (H.erase b)) := by
    rw [← spokes_insert,insert_erase hb]
  have h₂ : spokes v H = insert s(v,b) (spokes v (H.erase b)) := by
    rw [← spokes_insert,insert_erase hb]
  rw [strip,h₁,h₂,insert_union,union_insert,strip]

private theorem play_ticket_pair (huv : u ≠ v) (hu : u ∉ H) (hv : v ∉ H) (hb : b ∈ H)
    (ht : Play true (insert s(b,v) (board H)) true (Cover H)) :
    Play true (((board (insert u (insert v H))).erase s(u,b)).erase s(u,v))
      true (fun s => Cover (insert u (insert v H)) (insert s(u,b) s)) := by
  let T := insert s(b,v) (board H)
  let X := H.erase b
  have hub : u ≠ b := by rintro rfl; contradiction
  have hvb : v ≠ b := by rintro rfl; contradiction
  have hux : u ∉ X := fun h => hu ((erase_subset _ _) h)
  have hvx : v ∉ X := fun h => hv ((erase_subset _ _) h)
  have notb : b ∉ X := notMem_erase _ _
  have split : ((board (insert u (insert v H))).erase s(u,b)).erase s(u,v) =
      T ∪ strip u v X := by
    rw [board_two huv hu hv, strip_erase hb,union_insert,union_insert]
    change ((insert s(u,v) (insert s(u,b) (insert s(v,b)
      (board H ∪ strip u v X)))).erase s(u,b)).erase s(u,v) = _
    rw [erase_right_comm,erase_insert,erase_insert]
    · rw [show T = insert s(b,v) (board H) from rfl,insert_union,Sym2.eq_swap (a:=b) (b:=v)]
    · simp [huv,hub,hu,hux,notb]
    · simp [huv,hub,hvb,hu,hv,hux,hvx]
  have disj : Disjoint T (strip u v X) :=
    disjoint_insert_left.mpr ⟨by simp [notb,hvx],no_strip hu hv⟩
  rw [split]
  have useT : Play true T true (fun r => r ⊆ T ∧ Cover H r) :=
    ht.weaken (fun _ hs hp => ⟨hs,hp⟩)
  apply Play.merge useT (pair_columns hux hvx) disj (Or.inl rfl)
  rintro r s ⟨hr,cover⟩ ⟨hs,cs,ps⟩
  apply cover_pair huv hu hv
  · have r₀ : r.erase s(b,v) ⊆ board H := (erase_subset_erase s(b,v) hr).trans (erase_insert_subset _ _)
    have r₁ : score r u = 0 := by
      apply score_zero
      intro e he
      rcases mem_insert.mp (hr he) with rfl | h
      · simp [hub,huv]
      · obtain ⟨x,hx,y,hy,_,rfl⟩ := endpoints h
        rw [Sym2.mem_iff]
        grind
    have r₂ : score r v ≤ 1 := by
      have sub : r ⊆ insert s(b,v) (r.erase s(b,v)) := by
        intro e he
        by_cases h : e = s(b,v) <;> simp [h,he]
      have h₁ := score_mono sub v
      have h₂ := score_insert (r.erase s(b,v)) s(b,v) v
      rw [score_out r₀ hv] at h₂
      omega
    have s₀ := score_two_ends huv (show s(u,v) ∉ s by
      intro h; have := hs h; simp [hux,hvx] at this)
    have h₁ := score_union r s u
    have h₂ := score_union r s v
    have h₃ := score_insert (r ∪ s) s(u,b) u
    rw [score_insert_of_notMem (show v ∉ s(u,b) by simp [Ne.symm huv,hvb])]
    have hc : X.card = H.card - 1 := card_erase_of_mem hb
    have := card_pos.mpr (show H.Nonempty from ⟨b,hb⟩)
    omega
  · have ext (x : V) (hx : x ∈ H) :
        score (insert s(u,b) (r ∪ s)) x ≤ score r x + 1 := by
      have hxu : x ≠ u := by rintro rfl; contradiction
      have hxv : x ≠ v := by rintro rfl; contradiction
      have h₁ := score_union r s x
      by_cases hxb : x = b
      · subst x
        rw [score_separate hs hxu hxv notb] at h₁
        have h₂ := score_insert (r ∪ s) s(u,b) b
        omega
      · rw [score_insert_of_notMem (show x ∉ s(u,b) by simp [hxu,hxb])]
        have := ps x (mem_erase.mpr ⟨hxb,hx⟩)
        omega
    intro x hx
    obtain ⟨y,hy,hxy⟩ := cover x hx
    exact ⟨y,hy,by have := ext x hx; have := ext y hy; omega⟩

/-- If the defender wins with a ticket on each possible remaining subboard,
    the defender wins on the ordinary board with two more vertices. -/
theorem remove_pair (hc : F.card = n + 2) (hn : 1 ≤ n)
    (rule : ∀ (H : Finset V) (b v : V), H.card = n → b ∈ H → v ∉ H →
      Play true (insert s(b,v) (board H)) true (Cover H)) :
    Play true (board F) true (Cover F) := by
  by_cases ne : (board F).Nonempty
  · apply Play.attack ne
    intro e he
    obtain ⟨u,hfu,b,hfb,hub,rfl⟩ := endpoints he
    obtain ⟨v,hfv,hvu,hvb⟩ := fresh (by omega) hfu hfb hub
    let H := (F.erase u).erase v
    have huv := hvu.symm
    have hu : u ∉ H := by simp [H]
    have hv : v ∉ H := by simp [H]
    have hb : b ∈ H := by simp [H,hfb,hub.symm,hvb.symm]
    have hv' : v ∈ F.erase u := mem_erase.mpr ⟨hvu,hfv⟩
    have hc' : H.card = n := by
      unfold H
      rw [card_erase_of_mem hv',card_erase_of_mem hfu]
      omega
    have eq : insert u (insert v H) = F := by
      unfold H
      rw [insert_erase hv',insert_erase hfu]
    have move : s(u,v) ∈ (board F).erase s(u,b) := by
      simp [hfu,hfv,huv,hvb,hub]
    apply Play.take move
    have main := play_ticket_pair huv hu hv hb (rule _ _ _ hc' hb hv)
    rwa [eq] at main
  · rw [not_nonempty_iff_eq_empty.mp ne]
    apply Play.done
    intro x hx
    exact ⟨x,hx,by simp [hc]⟩

theorem step_three (hn : 3 ≤ n) (hm : n % 4 ≠ 3) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n+3) := by
  apply not_first (by omega)
  apply remove_pair (n:=n+1) (by simp) (by omega)
  intro H b v hc hb hv
  exact step_ticket hn hm h hc hb hv

end Star
