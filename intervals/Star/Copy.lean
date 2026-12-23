/- Relabel the complete subgraph, including its first move. -/
import Star.Bridge

open Finset Erdos778
namespace Star
variable {V D : Type*} [DecidableEq V] [DecidableEq D]
  {H : Finset V} {K : Finset D} {f : V → D} {n : ℕ}

omit [DecidableEq V] [DecidableEq D] in
theorem lift_edges (hf : Function.Injective f) : Function.Injective (Sym2.map f) := by
  intro e g
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction g using Sym2.inductionOn with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff, hf.eq_iff,imp_self]

theorem image_board (hf : Function.Injective f) (hi : ∀ x ∈ H, f x ∈ K)
    (hs : ∀ x ∈ K, ∃ y ∈ H, f y = x) : (board H).image (Sym2.map f) = board K := by
  ext e
  constructor
  · intro he
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    obtain ⟨p,hp,q,hq,hpq,rfl⟩ := endpoints hg
    rw [Sym2.map_mk,mem_board]
    exact ⟨hi _ hp,hi _ hq,hf.ne hpq⟩
  · intro he
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := endpoints he
    obtain ⟨p,hp,rfl⟩ := hs _ ha
    obtain ⟨q,hq,rfl⟩ := hs _ hb
    exact mem_image.mpr ⟨s(p,q),mem_board.mpr ⟨hp,hq,fun h => hab (congrArg f h)⟩,rfl⟩

theorem image_score (hf : Function.Injective f) (A : Edges V) (x : V) :
    score (A.image (Sym2.map f)) (f x) = score A x := by
  simp only [score,filter_image,card_image_of_injective _ (lift_edges hf)]
  congr 1
  ext e
  simp [Sym2.mem_map,hf.eq_iff]

theorem image_peak (hf : Function.Injective f) (hi : ∀ x ∈ H, f x ∈ K)
    (hs : ∀ x ∈ K, ∃ y ∈ H, f y = x) (hc : H.card = K.card) {A : Edges V}
    (h : Peak H A) : Peak K (A.image (Sym2.map f)) := by
  obtain ⟨hsub,w,hw,hmax,hmin,hstrong⟩ := h
  refine ⟨?_,f w,hi _ hw,?_,?_,?_⟩
  · rw [← image_board hf hi hs]
    exact image_mono _ hsub
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hs _ hy
    rw [image_score hf,image_score hf,← hc]
    exact hmax x hx
  · rwa [image_score hf,← hc]
  · rwa [image_score hf,← hc]

theorem Play.allow {E : Type*} [DecidableEq E] {U : Finset E} {t P}
    (h : Play false U t P) : Play true U t P := by
  induction h with
  | done hp => exact done hp
  | attack ne _ ih => exact attack ne ih
  | take hx _ ih => exact take hx ih
  | skip h => contradiction

theorem copy_first (hn : 3 ≤ n) (h : AliceWinsStar n) (hc : H.card = n) :
    Play false (board H) false (Peak H) := by
  let e : Fin n ≃ H := Fintype.equivOfCardEq (by simp [hc])
  let g : Fin n → V := fun x => e x
  have hg : Function.Injective g := fun _ _ h' => e.injective (Subtype.ext h')
  have hi : ∀ x ∈ univ, g x ∈ H := fun x _ => (e x).property
  have hs : ∀ x ∈ H, ∃ y ∈ univ, g y = x := by
    intro x hx
    refine ⟨e.symm ⟨x,hx⟩,mem_univ _,?_⟩
    simp [g]
  have hw := first_strategy n hn h false
  rw [← board_univ] at hw
  rw [← image_board hg hi hs]
  apply Play.rename (lift_edges hg) hw
  exact fun _ _ h' => image_peak hg hi hs (by simp [hc]) h'

private theorem swap_mem {x y : V} (hx : x ∈ H) (hy : y ∈ H) (z : V) :
    Equiv.swap x y z ∈ H ↔ z ∈ H := by
  by_cases hxz : z = x
  · subst z; simp [hx,hy]
  by_cases hyz : z = y
  · subst z; simp [hx,hy]
  rw [Equiv.swap_apply_of_ne_of_ne hxz hyz]

/-- A winning first move on a complete graph can be prescribed arbitrarily. -/
theorem copy_after_edge (hn : 3 ≤ n) (h : AliceWinsStar n) (hc : H.card = n)
    {e : Sym2 V} (he : e ∈ board H) :
    Play true ((board H).erase e) true (Peak H) := by
  have start : ∃ r ∈ board H, Play false ((board H).erase r) true (Peak H) := by
    generalize hg : board H = F at *
    have hw := copy_first hn h hc
    rw [hg] at hw
    cases hw with
    | done => simp at he
    | take hx step => exact ⟨_,hx,step⟩
    | skip h => contradiction
  obtain ⟨r,hr,step⟩ := start
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := endpoints he
  obtain ⟨p,hp,q,hq,hpq,rfl⟩ := endpoints hr
  let f := Equiv.swap p a
  let g := f.trans (Equiv.swap (f q) b)
  have f₁ : f p = a := Equiv.swap_apply_left _ _
  have f₂ : f q ≠ a := by rw [← f₁]; exact f.injective.ne hpq.symm
  have g₁ : g p = a := by
    change Equiv.swap (f q) b (f p) = a
    rw [f₁,Equiv.swap_apply_of_ne_of_ne f₂.symm hab]
  have g₂ : g q = b := Equiv.swap_apply_left _ _
  have hq' : f q ∈ H := (swap_mem hp ha q).mpr hq
  have incl (z : V) : g z ∈ H ↔ z ∈ H := (swap_mem hq' hb (f z)).trans (swap_mem hp ha z)
  have hi : ∀ x ∈ H, g x ∈ H := fun x => (incl x).mpr
  have hs : ∀ x ∈ H, ∃ y ∈ H, g y = x := by
    intro x hx
    obtain ⟨y,rfl⟩ := g.surjective x
    exact ⟨y,(incl y).mp hx,rfl⟩
  have result : Play true (((board H).erase s(p,q)).image (Sym2.map g)) true (Peak H) :=
    Play.rename (lift_edges g.injective) step.allow
      (fun _ _ hp' => image_peak g.injective hi hs rfl hp')
  rwa [image_erase (lift_edges g.injective),image_board g.injective hi hs,
    Sym2.map_mk,g₁,g₂] at result

end Star
