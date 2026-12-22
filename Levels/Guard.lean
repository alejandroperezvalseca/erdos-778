/- The maximum degree one player can secure regardless of the other player's score. -/
import Star.Copy
import Star.Spokes

open Finset Erdos778
open scoped Classical
namespace Levels
open Star

variable {V : Type*} [DecidableEq V] {n k t : ℕ} {H F X : Finset V} {u v : V} {turn : Bool}

/-- The player controlling the complement has degree at least k at some x in X.
Here n is the size of the whole complete graph. -/
def Guard (X : Finset V) (n k : ℕ) (R : Edges V) : Prop :=
  ∃ x ∈ X, score R x + k < n

theorem down (X : Finset V) (n k : ℕ) {A B : Edges V} (hs : A ⊆ B)
    (h : Guard X n k B) : Guard X n k A := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨x,hx,by have := score_mono hs x; omega⟩

/-- With turn true the player seeking a high degree goes second. -/
def Force (n : ℕ) (turn : Bool) (k : ℕ) :=
  Play false (boardEdges n) turn (Guard univ n k)

noncomputable def b (n : ℕ) := Nat.findGreatest (Force n true) n

theorem lower (h : Force n true k) : k ≤ b n := by
  obtain ⟨_,_,_,_,hh⟩ := Play.one_result h
  exact Nat.le_findGreatest (by omega) h

theorem attain (hn : 0 < n) : Force n true (b n) := by
  have zero : Force n true 0 := by
    refine ((Play.half (boardEdges n)).weaken ?_).normalize (fun _ _ => down _ _ _)
      (Subset.refl _)
    intro R hr _
    let x : Fin n := ⟨0,hn⟩
    refine ⟨x,mem_univ _,?_⟩
    have := score_mono hr x
    have := score_full x
    omega
  exact Nat.findGreatest_spec (Nat.zero_le n) zero

theorem copy (h : Force n turn k) (hc : H.card = n) :
    Play true (board H) turn (Guard H n k) := by
  let e : Fin n ≃ H := Fintype.equivOfCardEq (by simp [hc])
  let g : Fin n → V := fun x => e x
  have hg : Function.Injective g := fun _ _ h' => e.injective (Subtype.ext h')
  have hi : ∀ x ∈ univ, g x ∈ H := fun x _ => (e x).property
  have hs : ∀ x ∈ H, ∃ y ∈ univ, g y = x := by
    intro x hx
    refine ⟨e.symm ⟨x,hx⟩,mem_univ _,?_⟩
    simp [g]
  unfold Force at h
  rw [←board_univ] at h
  rw [←image_board hg hi hs]
  apply Play.rename (lift_edges hg) h.allow
  rintro A _ ⟨x,hx,hk⟩
  exact ⟨g x,hi x hx,by rwa [image_score hg]⟩

theorem ahead (h : Force n true k) : Force n false k :=
  (Play.skip rfl (Play.allow h)).normalize (fun _ _ => down _ _ _) (Subset.refl _)

theorem attach (hu : u ∉ H) (hv : v ∉ H) (sub : X ⊆ H)
    (h : Play true (board H) turn (Guard X n k)) :
    Play true (board H ∪ strip u v H) turn (Guard X (n+2) (k+1)) := by
  have ht : (turn && true) = turn := by simp
  rw [← ht]
  apply Play.merge h (pair_columns hu hv) (no_strip hu hv) (Or.inr rfl)
  rintro a b ⟨x,hx,hx'⟩ ⟨_,_,hb⟩
  refine ⟨x,hx,?_⟩
  have := hb x (sub hx)
  have := score_union a b x
  omega

theorem shift (h : Force n false k) (hc : F.card = n+2) :
    Play true (board F) true (Guard F (n+2) (k+1)) := by
  by_cases ne : (board F).Nonempty
  · apply Play.attack ne
    intro e he
    obtain ⟨u,hu,v,hv,uv,rfl⟩ := endpoints he
    let H := (F.erase u).erase v
    have hv' : v ∈ F.erase u := mem_erase.mpr ⟨uv.symm,hv⟩
    have h₁ : u ∉ H := by simp [H]
    have h₂ : v ∉ H := notMem_erase _ _
    have size : H.card = n := by
      unfold H
      rw [card_erase_of_mem hv',card_erase_of_mem hu,hc]
      omega
    have dec : F = insert u (insert v H) := by unfold H; rw [insert_erase hv',insert_erase hu]
    have no : s(u,v) ∉ board H ∪ strip u v H := by simp [h₁,h₂]
    rw [dec,board_two uv h₁ h₂,erase_insert no]
    apply (attach h₁ h₂ (Subset.refl H) (copy h size)).weaken
    rintro a _ ⟨x,hx,hb⟩
    refine ⟨x,by simp [hx],?_⟩
    rw [score_insert_of_notMem (by simp [show x ≠ u by grind,show x ≠ v by grind])]
    exact hb
  · obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < F.card by omega)
    exact (ne ⟨s(x,y),mem_board.mpr ⟨hx,hy,xy⟩⟩).elim

theorem step (h : Force n false k) : k+1 ≤ b (n+2) := by
  apply lower
  unfold Force
  rw [←board_univ]
  exact (shift h (by simp)).normalize (fun _ _ => down _ _ _) (Subset.refl _)

theorem grows {m : ℕ} (hm : 0 < m) : b m + 1 ≤ b (m+2) := step (ahead (attain hm))

end Levels
