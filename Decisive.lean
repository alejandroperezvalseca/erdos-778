/- Consequences for strategies and their possible centres. -/
import Decisive.Extremes

open Finset Erdos778 Star
namespace Decisive
variable {n : ℕ} {e : Sym2 (Fin n)} {Z : Finset (Fin n)}
    {P : Edges (Fin n) → Prop}

/-- Alice can force P with a strictly winning red vertex in Z. P may
    encode any extra restriction on the terminal red graph. -/
def Plan (Z : Finset (Fin n)) (P : Edges (Fin n) → Prop) : Prop :=
  Play false (boardEdges n) false fun B =>
    P (boardEdges n \ B) ∧ ∃ a ∈ Z, Beats (boardEdges n \ B) a

theorem Plan.result (hn : 3 ≤ n) (h : AliceWinsStar n) (p : Plan Z P)
    (he : e ∈ boardEdges n) :
    ∃ A ⊆ boardEdges n, P A ∧ ∃ a ∈ Z, ∃ z, Tight A e a z := by
  obtain ⟨A,B,eq,hd,low,hp,a,ha,win⟩ :=
    (prescribe hn h he).duel p (by decide)
  have heq : boardEdges n \ B = A := by
    rw [← eq]
    ext x
    simp only [mem_sdiff,mem_union]
    have no : x ∈ A → x ∉ B := fun hx => disjoint_left.mp hd hx
    grind
  rw [heq] at hp win
  have sub : A ⊆ boardEdges n := by rw [← eq]; exact subset_union_left
  exact ⟨A,sub,hp,a,ha,tight he win low⟩

/-- All but at most one vertex must be available as uniquely winning
    centres. -/
theorem Plan.size (hn : 3 ≤ n) (h : AliceWinsStar n) (p : Plan Z P) :
    n ≤ Z.card + 1 := by
  have hc : (univ \ Z).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have mem : s(x,y) ∈ boardEdges n := by
      rw [← board_univ]
      exact mem_board.mpr ⟨mem_univ _,mem_univ _,ne⟩
    obtain ⟨_,_,_,a,ha,z,hz⟩ := p.result hn h mem
    have aa : a ∈ s(x,y) := by rw [hz.ends]; simp
    rcases Sym2.mem_iff.mp aa with rfl|rfl
    · exact (mem_sdiff.mp hx).2 ha
    · exact (mem_sdiff.mp hy).2 ha
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hc
  omega

theorem decisive (hn : 3 ≤ n) (h : AliceWinsStar n) (he : e ∈ boardEdges n) :
    ∃ A ⊆ boardEdges n, ∃ a z, Tight A e a z := by
  have plan : Plan (univ : Finset (Fin n)) (fun _ => True) := by
    apply (first_strategy n hn h false).weaken
    rintro B hb ⟨_,x,hx,high,_⟩
    refine ⟨trivial,x,hx,?_⟩
    intro y
    have hxy := high y (mem_univ _)
    simp only [card_univ,Fintype.card_fin] at hxy
    have part := score_partition (sdiff_union_of_subset hb) sdiff_disjoint
    have := part x
    have := part y
    omega
  obtain ⟨A,sub,_,a,_,z,hz⟩ := plan.result hn h he
  exact ⟨A,sub,a,z,hz⟩

end Decisive
