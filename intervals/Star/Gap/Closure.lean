/- The two finite checks for a template cover every possible extension.
   The inductive invariant only needs an upper bound on the middle boards. -/
import Star.Gap.Names

open Finset
namespace Star.Gap
variable {L : List Tile} {T : Tile} {G U : Pos} {X : Finset ℕ}
    {x y : ℕ} {a : Sym2 ℕ}

def Returns (L : List Tile) (G : Pos) (a : Sym2 ℕ) : Prop :=
  a ∉ G.free → Middle (G.put a) → Listed L (G.put a)

theorem transport {f : Perm} (h : G.lab f = U)
    (r : Returns L U (a.map f)) : Returns L G a := by
  intro ha m
  have hn : a.map f ∉ (G.lab f).free := mt (img (lift_edges f.injective)).mp ha
  have mm := m.lab f
  rw [lab_put,h] at mm
  rw [h] at hn
  have back := (r hn mm).lab f.symm
  rw [← h, ← lab_put, lab_lab, Equiv.self_trans_symm,lab_refl] at back
  exact back

private theorem ordered_step {pin C} (h : verify L T pin C) (hxy : x < y)
    (hy : y < T.n+2) (hx : Apart (T.n+2) X) (hv : X.card % 2 = 0)
    (hz : pin = false → X = ∅) : Returns L (T.pos.pad X) s(x,y) := by
  intro hn m
  have ha : ordered (x,y) := by simp [ordered,hxy]
  have he : (x,y) ∉ T.es := by
    intro he
    exact hn (mem_union_left _ (mem_cells.mpr ⟨_,he,rfl⟩))
  exact verify_step h ha hy he hx hv hz m

theorem unused_step {pin C} (h : verify L T pin C) (hxy : x ≠ y)
    (hx : Apart T.n X) (hv : X.card % 2 = 0)
    (hz : pin = false → X = ∅) (xn : x ∉ X) (yn : y ∉ X) :
    Returns L (T.pos.pad X) s(x,y) := by
  have valid := Tile.valid (Bool.and_eq_true_iff.mp h).1
  obtain ⟨f,hf,fx,fy,spare⟩ := new_names hx x y xn yn
  apply transport (hf.pad valid.two valid.inside X)
  rw [Sym2.map_mk]
  have hv' : (X.image f).card % 2 = 0 := by rwa [card_image_of_injective _ f.injective]
  have hz' : pin = false → X.image f = ∅ := by intro hh; simp [hz hh]
  rcases lt_or_gt_of_ne (f.injective.ne hxy) with hlt | hlt
  · exact ordered_step h hlt fy spare hv' hz'
  · rw [Sym2.eq_swap]
    exact ordered_step h hlt fx spare hv' hz'

theorem covered_step (h : Covered L T) (hx : Apart T.n X) (hv : X.card % 2 = 0)
    (ha : ¬ a.IsDiag) : Returns L (T.pos.pad X) a := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := h
  have v := Tile.valid (Bool.and_eq_true_iff.mp hc).1
  induction a using Sym2.inductionOn with
  | _ x y =>
    have hxy : x ≠ y := by simpa using ha
    by_cases hz : X = ∅
    · exact unused_step hc hxy hx hv (fun _ => hz) (by simp [hz]) (by simp [hz])
    obtain ⟨i,hi,j,hj,hij,hx',hy'⟩ := take_two hv hz x y
    obtain ⟨f,hf,fi,fj⟩ := send_two (hx _ hi) (hx _ hj) hij
    let A : Finset ℕ := {i,j}
    let Y := (X \ A).image f
    have ca : A.card = 2 := card_pair hij
    have ax : A ⊆ X := by simp [A,insert_subset_iff,hi,hj]
    have dis : Disjoint A (X \ A) := disjoint_sdiff_self_right
    have dig : Disjoint (A.image f) Y := by
      apply disjoint_left.mpr
      intro z ha hy
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      exact disjoint_left.mp dis hk ((img f.injective).mp hy)
    have fa : A.image f = {T.n,T.n+1} := by simp [A,fi,fj]
    have eq : X.image f = A.image f ∪ Y := by
      unfold Y
      rw [← image_union,union_sdiff_of_subset ax]
    have relab : (T.pos.pad X).lab f = T.grow.pos.pad Y := by
      rw [hf.pad v.two v.inside X,eq,← pad_pad _ dig (by
        rw [card_image_of_injective _ f.injective,ca]),fa,T.pos_grow v.two]
    have high : Apart T.grow.n Y := by
      intro z hy
      have hh := hf.apart hx z (show z ∈ X.image f by rw [eq]; exact mem_union_right _ hy)
      have lo := disjoint_right.mp dig hy
      rw [fa,mem_insert,mem_singleton] at lo
      change T.n + 2 ≤ z
      omega
    have even : Y.card % 2 = 0 := by
      unfold Y
      rw [card_image_of_injective _ f.injective,card_sdiff_of_subset ax,ca]
      omega
    apply transport relab
    rw [Sym2.map_mk]
    exact unused_step hd (f.injective.ne hxy) high even (by simp)
      (mt (img f.injective).mp hx') (mt (img f.injective).mp hy')

theorem Listed.closed (hc : ∀ t ∈ L, Covered L t)
    (h : Listed L G) (ha : ¬ a.IsDiag) : Returns L G a := by
  obtain ⟨t,ht,X,hx,hv,f,rfl⟩ := h
  have nr : ¬ (a.map f.symm).IsDiag := by
    induction a using Sym2.inductionOn with
    | _ i j => simpa using ha
  apply transport (f := f.symm) (U := t.pos.pad X) _ (covered_step (hc t ht) hx hv nr)
  rw [lab_lab,Equiv.self_trans_symm,lab_refl]

def UnitStart (L : List Tile) : Prop :=
  ∀ G : Pos, G.free = ∅ → G.red = false → (∃ w, ∀ i, G.p i = if w = i then 1 else 0) →
    Listed L G

theorem classify (base : UnitStart L) (cover : ∀ t ∈ L, Covered L t)
    {G : Pos} {H} (legal : Legal G H) (m : Middle G) : Listed L G := by
  by_cases ne : G.free.Nonempty
  · obtain ⟨T,e,hd,hn,hg,hlt,ht,mt⟩ := descend legal m ne
    have h := classify base cover ht mt
    rw [hg] at m ⊢
    exact h.closed cover hd hn m
  · have z := not_nonempty_iff_eq_empty.mp ne
    obtain ⟨r,h⟩ := endgame legal m z
    exact base G z r h
termination_by G.free.card

end Star.Gap
