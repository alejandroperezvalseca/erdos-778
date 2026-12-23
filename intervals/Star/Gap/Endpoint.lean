/-
The endpoint of the interval theorem. The winners on two, three and six
vertices are known. On six vertices use one adaptive reply and then pairs.
-/
import Star.Gap.Strategy

open Finset Erdos778
open scoped Classical
namespace Star.Gap

private def remaining : Links :=
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- After 01, Bob takes 02. Each row gives the second red edge, Bob's
    reply, five pairs and a last singleton, which we can concede to red. -/
private def defense : Plan := .fan (0,2)
  [((0,3),[(0,4),(1,2),(1,4),(1,3),(1,5),(2,3),(3,4),(2,4),(3,5),(2,5),(4,5),(0,5)]),
   ((0,4),[(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(4,5),(2,4),(3,4),(2,5),(3,5),(0,5)]),
   ((0,5),[(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(4,5),(2,4),(3,4),(2,5),(3,5),(0,4)]),
   ((1,2),[(1,3),(0,3),(2,3),(0,4),(2,4),(0,5),(2,5),(1,4),(3,4),(1,5),(3,5),(4,5)]),
   ((1,3),[(0,4),(0,3),(3,5),(1,2),(1,4),(1,5),(2,4),(2,3),(3,4),(2,5),(4,5),(0,5)]),
   ((1,4),[(0,3),(0,4),(4,5),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(2,5),(3,5),(0,5)]),
   ((1,5),[(0,3),(0,5),(4,5),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(2,5),(3,5),(0,4)]),
   ((2,3),[(0,3),(0,4),(1,4),(0,5),(1,5),(1,2),(1,3),(2,4),(3,4),(2,5),(3,5),(4,5)]),
   ((2,4),[(0,4),(0,3),(1,3),(0,5),(1,5),(1,2),(1,4),(2,3),(3,4),(2,5),(4,5),(3,5)]),
   ((2,5),[(0,5),(0,3),(1,3),(0,4),(1,4),(1,2),(1,5),(2,3),(3,5),(2,4),(4,5),(3,4)]),
   ((3,4),[(0,5),(0,4),(1,4),(1,2),(1,5),(1,3),(2,5),(2,3),(3,5),(2,4),(4,5),(0,3)]),
   ((3,5),[(0,4),(0,5),(1,5),(1,2),(1,4),(1,3),(2,4),(2,3),(3,4),(2,5),(4,5),(0,3)]),
   ((4,5),[(0,3),(0,5),(1,5),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(2,5),(3,5),(0,4)])]

private def protects (A : Links) : Bool :=
  let d := pts ((0,1)::A)
  (List.range 6).all fun i =>
    (List.range 6).any fun j => decide (d.count i + d.count j + 1 ≤ 6)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem checked_six : defense.check protects remaining = true := by decide +kernel

private theorem covers_six {A : Cells} (h : realizes protects A) :
    Cover (range 6) (insert s(0,1) A) := by
  obtain ⟨L,hL,hA⟩ := h
  have sub : insert s(0,1) A ⊆ cells ((0,1)::L) := by
    rw [cells_cons]
    exact insert_subset_insert _ hA
  have upper (i : ℕ) := (score_mono sub i).trans (score_bound _ i)
  simp only [protects,List.all_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq] at hL
  intro i hi
  obtain ⟨j,hj,b⟩ := hL i (mem_range.mp hi)
  refine ⟨j,mem_range.mpr hj,?_⟩
  rw [card_range]
  exact (Nat.add_le_add_right (Nat.add_le_add (upper i) (upper j)) 1).trans b

private theorem peak_down {H : Finset ℕ} {A B : Cells} (sub : A ⊆ B)
    (h : Peak H B) : Peak H A := by
  obtain ⟨hb,w,hw,all,lt,extra⟩ := h
  have h₁ := score_mono sub w
  refine ⟨sub.trans hb,w,hw,fun v hv => ?_,by omega,fun he => ?_⟩
  · have := score_mono sub v
    specialize all v hv
    omega
  · specialize extra he
    omega

theorem six : ¬ AliceWinsStar 6 := by
  intro h
  let e : Sym2 ℕ := s(0,1)
  have he : e ∈ board (range 6) := by simp [e]
  have no : e ∉ (board (range 6)).erase e := notMem_erase _ _
  have red := copy_after_edge (by decide : 3 ≤ 6) h (card_range 6) he
  have blue := Plan.sound (by decide +kernel : (remaining.map edge).Nodup) checked_six
  have eq : cells remaining = (board (range 6)).erase e := by
    unfold e
    decide +kernel
  rw [eq] at blue
  have d := blue.normalize (fun _ _ h' ⟨L,hL,hs⟩ => ⟨L,hL,h'.trans hs⟩) (Subset.refl _)
  have a := red.normalize (fun _ _ => peak_down) (Subset.refl _)
  obtain ⟨R,B,un,sep,hR,_,w,hw,small,_⟩ := d.duel a (by decide)
  have full : insert e R ∪ B = board (range 6) := by
    rw [insert_union,un,insert_erase he]
  have dis : Disjoint (insert e R) B :=
    disjoint_insert_left.mpr ⟨fun hb => no (un ▸ mem_union_right _ hb),sep⟩
  have de (i : ℕ) (hi : i ∈ range 6) :
      score (insert e R) i + score B i + 1 = (range 6).card := by
    rw [← score_add dis,full]
    exact board_degree hi
  obtain ⟨x,hx,b⟩ := covers_six hR w hw
  change score (insert e R) w + score (insert e R) x + 1 ≤ (range 6).card at b
  specialize small x hx
  have := de x hx
  have := de w hw
  omega

/-- On two or three vertices Alice can finish with degree n−1 while
    Bob has at most n−2 edges. -/
theorem tiny {n : ℕ} (hn : n = 2 ∨ n = 3) : AliceWinsStar n := by
  have count : (boardEdges n).card = 2 * n - 3 := by
    rw [card_boardEdges]
    rcases hn with rfl | rfl <;> decide
  unfold AliceWinsStar
  apply to_first (P := fun B => B.card + 2 ≤ n)
  · intro R B he hd hb
    have sr : R ⊆ boardEdges n := he ▸ subset_union_left
    have sb : B ⊆ boardEdges n := he ▸ subset_union_right
    have card := congrArg Finset.card he
    rw [card_union_of_disjoint hd,count] at card
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    obtain ⟨y,hy⟩ := (graphOf B).exists_maximal_degree_vertex
    rw [hy,← score_graphOf sb y]
    have := score_le_card B y
    have upper : ∑ v, score R v ≤ ∑ _v : Fin n, (graphOf R).maxDegree := by
      apply Finset.sum_le_sum
      intro v _
      rw [score_graphOf sr]
      exact (graphOf R).degree_le_maxDegree v
    rw [sum_score sr,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at upper
    rcases hn with rfl | rfl <;> omega
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (boardEdges n).card by omega)
    apply Play.take hx
    apply (Play.half ((boardEdges n).erase x)).normalize (fun _ _ sub h =>
      ⟨sub.trans h.1,(Nat.mul_le_mul_left 2 (card_le_card sub)).trans h.2⟩)
      (Subset.refl _) |>.weaken
    intro A _ h
    have h' := h.2
    rw [card_erase_of_mem hx,count] at h'
    omega

end Star.Gap
