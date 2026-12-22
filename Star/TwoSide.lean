/- Two spokes with distinct endpoints in the smaller complete graph have
   already been claimed. Pair their two unused partners with one another. -/
import Star.Pair

open Finset
namespace Star
variable {V : Type*} [DecidableEq V] {H : Finset V} {u v x y p q : V}
  {e f : Sym2 V} {A B : Edges V}

/-- One unit of slack in one surviving column is allowed by a strict win. -/
def Margin (u v : V) (H : Finset V) (s : Edges V) : Prop :=
  score s u + score s v ≤ H.card + 1 ∧
  (∀ z ∈ H, score s z ≤ 2) ∧
  (∀ z ∈ H, ∀ w ∈ H, z ≠ w → score s z + score s w ≤ 3)

theorem cover_of_margin (huv : u ≠ v) (hu : u ∉ H) (hv : v ∉ H)
    (win : Peak H A) (mgr : Margin u v H B) :
    Cover (insert u (insert v H)) (A ∪ B) := by
  obtain ⟨sub,w,hw,hpeak,hsmall,_⟩ := win
  obtain ⟨sum,one,two⟩ := mgr
  apply cover_pair huv hu hv
  · have h₁ := score_union A B u
    have h₂ := score_union A B v
    rw [score_out sub hu] at h₁
    rw [score_out sub hv] at h₂
    omega
  · intro z hz
    refine ⟨w,hw,?_⟩
    have h₁ := score_union A B w
    by_cases h : z = w
    · subst z; have := one w hw; omega
    · have h₂ := score_union A B z
      have h₃ := two z hz w hw h
      have := hpeak z hz
      omega

private theorem two_starts (hu : u ∉ H) (hv : v ∉ H)
    (hp : p = u ∨ p = v) (hq : q = u ∨ q = v) (hxy : x ≠ y)
    (h : Paired u v (H \ {x,y}) A) (z : V) (hz : z ∈ H) :
    score (insert s(p,x) (insert s(q,y) A)) z ≤ 1 := by
  have hzu : z ≠ u := by rintro rfl; contradiction
  have hzv : z ≠ v := by rintro rfl; contradiction
  have hzp : z ≠ p := by grind
  have hzq : z ≠ q := by grind
  by_cases hx : z = x
  · have h0 := score_separate h.1 hzu hzv (by simp [hx])
    have h₁ := score_insert (insert s(q,y) A) s(p,x) z
    rw [score_insert_of_notMem (show z ∉ s(q,y) by simp [hx, hxy,show x ≠ q by grind])] at h₁
    omega
  rw [score_insert_of_notMem (show z ∉ s(p,x) by simp [hzp,hx])]
  by_cases hy : z = y
  · have h0 := score_separate h.1 hzu hzv (by simp [hy])
    have := score_insert A s(q,y) z
    omega
  rw [score_insert_of_notMem (show z ∉ s(q,y) by simp [hzq,hy])]
  exact h.2.2 z (by simp [hz,hx,hy])

theorem strip_away (hu : u ∉ H) (hv : v ∉ H)
    (hx : x ∈ H) (hy : y ∈ H) : s(x,y) ∉ strip u v H := by
  rw [pair_strip]
  grind

theorem two_side (huv : u ≠ v) (hu : u ∉ H) (hv : v ∉ H)
    (hp : p = u ∨ p = v) (hq : q = u ∨ q = v)
    (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
    Play true (((strip u v H).erase s(p,x)).erase s(q,y)) true
      (fun r => Margin u v H (insert s(p,x) (insert s(q,y) r))) := by
  let X := H \ {x,y}
  let C : Finset V := {x,y}
  let L := ((strip u v C).erase s(p,x)).erase s(q,y)
  have hc : C ⊆ H := by simp [C,insert_subset_iff,hx,hy]
  have huc : u ∉ C := fun h => hu (hc h)
  have hvc : v ∉ C := fun h => hv (hc h)
  have hux : u ∉ X := fun h => hu ((sdiff_subset) h)
  have hvx : v ∉ X := fun h => hv ((sdiff_subset) h)
  have ec : s(p,x) ∈ strip u v C := pair_strip.mpr (Or.inl ⟨hp,by simp [C]⟩)
  have fc : s(q,y) ∈ strip u v C := pair_strip.mpr (Or.inl ⟨hq,by simp [C]⟩)
  have ne : s(q,y) ≠ s(p,x) := by rw [Ne,Sym2.eq_iff]; grind
  have disj : Disjoint (strip u v X) (strip u v C) := by
    apply disjoint_left.mpr
    intro e ha hb
    obtain ⟨a,ha',b,hb',rfl⟩ := strip_ends ha
    rw [pair_strip] at hb
    have bC : b ∉ C := (mem_sdiff.mp hb').2
    grind
  have split : ((strip u v H).erase s(p,x)).erase s(q,y) = strip u v X ∪ L := by
    have t : strip u v H = strip u v X ∪ strip u v C := by
      ext z
      induction z using Sym2.inductionOn with
      | _ a b =>
        change s(a,b) ∈ strip u v H ↔ s(a,b) ∈ strip u v (H \ C) ∪ strip u v C
        simp only [mem_union,pair_strip,mem_sdiff]
        grind
    rw [t,erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp disj ec),
      erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp disj fc)]
  have lsub : L ⊆ strip u v C := (erase_subset _ _).trans (erase_subset _ _)
  have lc : L.card ≤ 2 := by
    have c := card_union_le (spokes u C) (spokes v C)
    rw [card_spokes,card_spokes,show C.card = 2 from card_pair hxy] at c
    unfold L
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,fc⟩),card_erase_of_mem ec,strip]
    omega
  rw [split]
  apply Play.merge (pair_columns hux hvx) (Play.half L) (disj.mono_right lsub) (Or.inl rfl)
  rintro r t hr ⟨ht,ct⟩
  have ct' : t.card ≤ 1 := by omega
  have hsub : t ⊆ strip u v C := ht.trans lsub
  have rdeg := two_starts hu hv hp hq hxy hr
  rw [← insert_union,← insert_union]
  let S := insert s(p,x) (insert s(q,y) r)
  have allbound := score_union S t
  refine ⟨?_,?_,?_⟩
  · have habs : s(u,v) ∉ S ∪ t := by
      have h₁ : s(u,v) ∉ strip u v C := by simp [huc,hvc]
      have h₂ : s(u,v) ∉ r := fun h => by have := hr.1 h; simp [hux,hvx] at this
      simp only [S,mem_union,mem_insert]
      grind
    have hs := score_two_ends huv habs
    have hn : X.card + 2 = H.card := by
      change (H \ C).card + 2 = H.card
      rw [← show C.card = 2 from card_pair hxy,card_sdiff_add_card_eq_card hc]
    have cr : r.card ≤ X.card := hr.2.1
    have c₁ := card_insert_le s(p,x) (insert s(q,y) r)
    have c₂ := card_insert_le s(q,y) r
    have c₃ := card_union_le S t
    change score (S ∪ t) u + score (S ∪ t) v ≤ _
    unfold S at *
    omega
  · intro z hz
    have h₁ := allbound z
    have h₂ : score S z ≤ 1 := rdeg z hz
    have h₃ := score_le_card t z
    change score (S ∪ t) z ≤ _
    omega
  · intro z hz w hw hzw
    have h₁ := allbound z
    have h₂ := allbound w
    have h₃ : score S z ≤ 1 := rdeg _ hz
    have h₄ : score S w ≤ 1 := rdeg _ hw
    have h₅ := score_two_ends hzw (show s(z,w) ∉ t by
      intro h; have h' := pair_strip.mp (hsub h); grind)
    change score (S ∪ t) z + score (S ∪ t) w ≤ _
    omega
end Star
