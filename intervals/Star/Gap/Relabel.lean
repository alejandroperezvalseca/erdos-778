/- Changes of vertex labels and the two-row extension of a board. -/
import Star.Gap.Position

open Finset
namespace Star.Gap
variable {G T : Pos} {X Y : Finset ℕ}

@[ext] theorem Pos.ext (he : G.free = T.free) (hp : ∀ i, G.p i = T.p i)
    (ht : G.red = T.red) : G = T := by
  cases G; cases T
  simp_all
  exact funext hp

def Pos.lab (G : Pos) (f : Perm) : Pos :=
  ⟨G.free.image (Sym2.map f), fun i => G.p (f.symm i), G.red⟩

@[simp] theorem lab_refl (G : Pos) : G.lab (Equiv.refl _) = G := by
  refine Pos.ext ?_ (fun _ => rfl) rfl
  have h : Sym2.map (Equiv.refl ℕ) = id := by
    funext e
    induction e using Sym2.inductionOn with
    | _ x y => rfl
  change G.free.image (Sym2.map (Equiv.refl ℕ)) = G.free
  rw [h, image_id]

theorem lab_lab (G : Pos) (f g : Perm) :
    (G.lab f).lab g = G.lab (f.trans g) := by
  refine Pos.ext ?_ (fun _ => rfl) rfl
  simp only [Pos.lab,image_image]
  congr 1
  funext e
  induction e using Sym2.inductionOn with
  | _ x y => rfl

theorem lab_put (G : Pos) (f : Perm) (e : Sym2 ℕ) :
    (G.put e).lab f = (G.lab f).put (e.map f) := by
  refine Pos.ext ?_ ?_ rfl
  · simp [Pos.put,Pos.lab]
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    induction e using Sym2.inductionOn with
    | _ x y => simp [Pos.put,Pos.lab,point,Sym2.mem_iff]

theorem wins_lab {h : ℤ} {f : Perm} (s : Play false G.free (!G.red) (Wins h G.p)) :
    Play false (G.lab f).free (!(G.lab f).red) (Wins h (G.lab f).p) := by
  apply Play.rename (lift_edges f.injective) s
  rintro A _ ⟨w, hw, hi⟩
  have eq (i) : gain (G.lab f).p (A.image (Sym2.map f)) (f i) = gain G.p A i := by
    simp only [gain,Pos.lab,Equiv.symm_apply_apply,image_score f.injective]
  refine ⟨f w,by rwa [eq],fun i => ?_⟩
  obtain ⟨j,rfl⟩ := f.surjective i
  rw [eq,eq]
  exact hi j

theorem Middle.lab (h : Middle G) (f : Perm) : Middle (G.lab f) := by
  refine ⟨wins_lab h.1,fun k => h.2 ?_⟩
  have a := wins_lab (G := G.lab f) (f := f.symm) k
  simpa only [lab_lab, Equiv.self_trans_symm, lab_refl] using a

/-- Add X common neighbours of 0 and 1. Neutral pairs increase the two
    credits by one each. Every new vertex has credit one. -/
def bonus (X : Finset ℕ) (i : ℕ) : ℤ :=
  if i = 0 ∨ i = 1 then (X.card / 2 : ℕ) else if i ∈ X then 1 else 0

def Pos.pad (G : Pos) (X : Finset ℕ) : Pos :=
  ⟨G.free ∪ strip 0 1 X, fun i => G.p i + bonus X i, G.red⟩

@[simp] theorem pad_empty (G : Pos) : G.pad ∅ = G := by
  ext1 <;> simp [Pos.pad,strip,spokes,bonus]

theorem pad_pad (G : Pos) (hd : Disjoint X Y) (he : X.card % 2 = 0) :
    (G.pad X).pad Y = G.pad (X ∪ Y) := by
  refine Pos.ext ?_ ?_ rfl
  · simp only [Pos.pad]
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => simp only [mem_union,pair_strip]; tauto
  · intro i
    simp only [Pos.pad,bonus,card_union_of_disjoint hd,mem_union]
    have hn : i ∈ X → i ∉ Y := fun hi => disjoint_left.mp hd hi
    by_cases hr : i = 0 ∨ i = 1
    · simp only [hr, ↓reduceIte]; omega
    · by_cases hi : i ∈ X
      · simp [hr,hi,hn hi]
      · simp [hr,hi]

theorem img {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {x : α} {s : Finset α} : f x ∈ s.image f ↔ x ∈ s := by
  simp [mem_image,hf.eq_iff]

theorem lab_pad {f : Perm} (G : Pos) (X : Finset ℕ)
    (hr : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 1 ∧ f 1 = 0)) :
    (G.pad X).lab f = (G.lab f).pad (X.image f) := by
  have hubs (i) : (f i = 0 ∨ f i = 1) ↔ (i = 0 ∨ i = 1) := by
    have := f.injective.eq_iff (a := i) (b := 0)
    have := f.injective.eq_iff (a := i) (b := 1)
    grind
  refine Pos.ext ?_ ?_ rfl
  · simp only [Pos.pad,Pos.lab,image_union]
    congr 1
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨i,rfl⟩ := f.surjective a
      obtain ⟨j,rfl⟩ := f.surjective b
      rw [← Sym2.map_mk,img (lift_edges f.injective)]
      simp only [Sym2.map_mk,pair_strip,hubs,img f.injective]
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    simp only [Pos.pad,Pos.lab,bonus,Equiv.symm_apply_apply,hubs,
      card_image_of_injective _ f.injective,img f.injective]

theorem pad_put (G : Pos) (e : Sym2 ℕ) (X : Finset ℕ) :
    (G.pad X).put e = (G.put e).pad X := by
  ext1
  · simp [Pos.pad,Pos.put]
  · simp only [Pos.pad,Pos.put]; exact add_right_comm _ _ _
  · rfl

/-- The extra labels have not previously been used by the small board. -/
def Apart (n : ℕ) (X : Finset ℕ) : Prop := ∀ i ∈ X, n ≤ i

def Inside (G : Pos) (n : ℕ) : Prop :=
  G.free ⊆ board (range n) ∧ ∀ i, n ≤ i → G.p i = 0

theorem Apart.mono {a b : ℕ} (h : Apart b X) (hle : a ≤ b) : Apart a X :=
  fun i hi => hle.trans (h i hi)

theorem Apart.excl {n i : ℕ} (h : Apart n X) (hi : i < n) : i ∉ X :=
  fun e => (h i e).not_gt hi

theorem strip_disjoint {n} (hg : Inside G n) (hx : Apart n X) :
    Disjoint G.free (strip 0 1 X) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨u,hu,v,hv,_,rfl⟩ := endpoints (hg.1 he)
  have := hx.excl (mem_range.mp hu)
  have := hx.excl (mem_range.mp hv)
  simp_all only [pair_strip, and_false,or_self]

end Star.Gap
