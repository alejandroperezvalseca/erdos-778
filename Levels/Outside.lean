/- Threats on vertices which Alice has not yet used. -/
import Levels.Guard

open Finset Erdos778
namespace Levels
open Star

variable {V : Type*} [DecidableEq V] {n k t : ℕ} {H F X D : Finset V} {u v : V}
  {turn : Bool}

theorem extend (huv : u ≠ v) (hu : u ∉ H) (hv : v ∉ H) (sub : X ⊆ H)
    (h : Play true (board H) true (Guard X n k)) :
    Play true (board (insert u (insert v H))) true (Guard X (n+2) (k+1)) := by
  let Z : Edges V := {s(u,v)}
  have no : s(u,v) ∉ board H ∪ strip u v H := by simp [hu,hv]
  have sep : Disjoint (board H ∪ strip u v H) Z := disjoint_singleton_right.mpr no
  rw [board_two huv hu hv,←union_singleton]
  apply Play.merge (attach hu hv sub h) (Play.half Z) sep (Or.inl rfl)
  rintro a b ⟨x,hx,hb⟩ ⟨hs,_⟩
  have hh := sub hx
  have z : score b x = 0 := by
    apply score_zero
    intro e he
    rw [mem_singleton.mp (hs he),Sym2.mem_iff]
    grind
  exact ⟨x,hx,by have := score_union a b x; omega⟩

theorem pad (hnt : X.card = n) (hn : 0 < n) (sep : Disjoint X D) (size : D.card = 2*t) :
    Play true (board (X ∪ D)) true (Guard X (n+2*t) (b n+t)) := by
  induction t generalizing D with
  | zero =>
    have : D = ∅ := card_eq_zero.mp (by omega)
    simpa [this] using copy (attain hn) hnt
  | succ t ih =>
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < D.card by omega)
    let T := (D.erase u).erase v
    have d : T ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
    have hv' : v ∈ D.erase u := mem_erase.mpr ⟨uv.symm,hv⟩
    have count : T.card = 2*t := by
      unfold T
      rw [card_erase_of_mem hv',card_erase_of_mem hu]
      omega
    have nu : u ∉ X ∪ T := by simp [T,disjoint_right.mp sep hu]
    have nv : v ∉ X ∪ T := by simp [T,disjoint_right.mp sep hv]
    have dec : X ∪ D = insert u (insert v (X ∪ T)) := by
      unfold T
      rw [←union_insert,←union_insert,insert_erase hv',insert_erase hu]
    rw [dec,show n + 2*(t+1) = n+2*t+2 by omega,←Nat.add_assoc]
    exact extend uv nu nv subset_union_left (ih (sep.mono_right d) count)

theorem avoid {U R : Edges (Fin n)} {D : Finset (Fin n)}
    (hn : 2*t < n) (hs : U ⊆ boardEdges n) (hr : R ⊆ board D) (hd : D.card ≤ 2*t) :
    Play false U turn (Guard univ n (b (n-2*t)+t) ∘ (R ∪ ·)) := by
  obtain ⟨Y,dy,size⟩ := exists_superset_card_eq hd (by simp; omega)
  let X := univ \ Y
  have count : X.card = n-2*t := by
    rw [show X = _ from rfl,card_sdiff_of_subset (subset_univ _),size]
    simp
  have sep : Disjoint X Y := sdiff_disjoint
  have a := pad count (by omega) sep size
  rw [show X ∪ Y = univ from sdiff_union_of_subset (subset_univ _),
    board_univ,Nat.sub_add_cancel (by omega)] at a
  have h : Play true (boardEdges n) turn (Guard X n (b (n-2*t)+t)) := by
    cases turn
    · exact .skip rfl a
    · exact a
  apply (h.normalize (fun _ _ => down _ _ _) hs).weaken
  rintro r _ ⟨x,hx,hh⟩
  have off : x ∉ D := fun he => (mem_sdiff.mp hx).2 (dy he)
  have := score_out hr off
  have := score_union R r x
  exact ⟨x,mem_univ _,by dsimp only; omega⟩

end Levels
