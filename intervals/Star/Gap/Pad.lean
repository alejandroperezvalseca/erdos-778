/- Both players can limit the opponent to half of each new row.
   Each new column vertex can cost at most one unit of margin. -/
import Star.Gap.Relabel

open Finset
namespace Star.Gap
variable {G : Pos} {X : Finset ℕ} {n : ℕ}

theorem disj_rows (h0 : 0 ∉ X) (_h1 : 1 ∉ X) :
    Disjoint (spokes 0 X) (spokes 1 X) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨i,hi,rfl⟩ := mem_spokes.mp he
  simp [h0] at hf

theorem score_row (X : Finset ℕ) (u i : ℕ) :
    score (spokes u X) i = if i = u then X.card else if i ∈ X then 1 else 0 := by
  by_cases hu : i = u
  · subst i
    have e : (spokes u X).filter (u ∈ ·) = spokes u X := by
      apply filter_true_of_mem
      intro e he
      obtain ⟨x, _, rfl⟩ := mem_spokes.mp he
      simp
    rw [score,e,card_spokes,ite_eq_left rfl]
  rw [ite_eq_right hu]
  by_cases hx : i ∈ X
  · have e : (spokes u X).filter (i ∈ ·) = {s(u,i)} := by
      ext z
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hz,hi⟩
        obtain ⟨x,_,rfl⟩ := mem_spokes.mp hz
        exact congrArg (fun r => s(u,r)) ((Sym2.mem_iff.mp hi).resolve_left hu).symm
      · rintro rfl; simp [hx]
    rw [score,e,card_singleton,ite_eq_left hx]
  rw [ite_eq_right hx]
  apply score_zero
  intro e he
  obtain ⟨x,h,rfl⟩ := mem_spokes.mp he
  simp [hu, show i ≠ x by rintro rfl; contradiction]

theorem pad_margin (hn : 2 ≤ n) (hg : Inside G n) (hx : Apart n X)
    (he : X.card % 2 = 0) (i : ℕ) :
    (G.pad X).margin i = G.margin i + bonus X i := by
  have h0 := hx.excl (show 0 < n by omega)
  have h1 := hx.excl (show 1 < n by omega)
  simp only [Pos.margin,Pos.pad,score_add (strip_disjoint hg hx)]
  simp only [strip,
    score_add (disj_rows h0 h1),score_row,bonus]
  by_cases h : i = 0
  · subst i; simp; split <;> omega
  by_cases h' : i = 1
  · subst i; simp; split <;> omega
  by_cases hi : i ∈ X <;> simp [h,h',hi]
  all_goals split <;> omega

theorem extend_bound (hn : 2 ≤ n) (hg : Inside G n) (hx : Apart n X)
    (he : X.card % 2 = 0)
    (c : Play true G.free false (Bound G.k G.margin)) :
    ¬ Middle (G.pad X) := by
  have h0 := hx.excl (show 0 < n by omega)
  have h1 := hx.excl (show 1 < n by omega)
  have side : Play true (strip 0 1 X) true
      (fun B => B ⊆ strip 0 1 X ∧ ∀ i, (score B i : ℤ) ≤
          bonus X i + if i ∈ X then 1 else 0) := by
    apply Play.merge (Play.half _) (Play.half _) (disj_rows h0 h1) (Or.inl rfl)
    rintro a b ⟨ha,ca⟩ ⟨hb,cb⟩
    rw [card_spokes] at ca cb
    refine ⟨union_subset_union ha hb,fun i => ?_⟩
    have hs := score_union a b i
    have sa := score_mono ha i
    have sb := score_mono hb i
    rw [score_row] at sa sb
    have := score_le_card a i
    have := score_le_card b i
    unfold bonus
    by_cases h : i = 0
    · subst i; simp [h0] at *; omega
    by_cases h' : i = 1
    · subst i; simp [h1] at *; omega
    by_cases hi : i ∈ X <;> simp [h,h',hi] at sa sb ⊢ <;> omega
  apply excludes
  have c' := c.weaken (Q := fun A => A ⊆ G.free ∧ Bound G.k G.margin A)
    (fun _ h h' => ⟨h,h'⟩)
  apply Play.merge c' side (strip_disjoint hg hx) (Or.inr rfl)
  rintro A B ⟨sub,w, hw, hwi⟩ ⟨_,hB⟩
  have kn : 0 ≤ G.k := by unfold Pos.k; split <;> decide
  have zero (i) (hi : i ∈ X) : G.margin i = 0 := by
    have no := score_out hg.1 (show i ∉ range n by simp [hx i hi])
    simp [Pos.margin,hg.2 i (hx i hi),no]
  have nw : w ∉ X := by
    intro hh
    unfold gain at hw
    rw [zero w hh] at hw
    omega
  have inc (i) (hi : i ∉ X) : gain G.margin A i ≤ gain (G.pad X).margin (A ∪ B) i := by
    specialize hB i
    rw [ite_eq_right hi] at hB
    unfold gain
    rw [pad_margin hn hg hx he]
    have := score_union A B i
    omega
  have hw' := hw.trans (inc w nw)
  refine ⟨w, hw', fun i => ?_⟩
  change G.k ≤ _
  by_cases hi : i ∈ X
  · have no : score A i = 0 := score_out (sub.trans hg.1) (by simp [hx i hi])
    have hb := hB i
    rw [ite_eq_left hi] at hb
    have hs := score_union A B i
    unfold gain at *
    rw [pad_margin hn hg hx he i,zero i hi]
    omega
  · exact (hwi i).trans (add_le_add (inc w nw) (inc i hi))

end Star.Gap
