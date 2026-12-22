/- A concrete positive discrepancy for both move orders of the
one-sided degree game. The two strategies are separate. -/
import Degree.Lower
import Levels.Guard
import Mathlib.Analysis.Real.Sqrt

open Finset Erdos778 Star
noncomputable section
namespace Degree

def bound (n : ℕ) : ℝ := Real.sqrt (((n:ℝ)^2-1)/(112*n))

theorem bound_spec {n : ℕ} (hn : 3 ≤ n) :
    0 < bound n ∧ 112*(n:ℝ)*bound n ^ 2 = (n:ℝ)^2-1 := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 0 < (n:ℝ)^2-1 := by nlinarith
  have h' : 0 < 112*(n:ℝ) := by linarith
  unfold bound
  constructor
  · exact Real.sqrt_pos.mpr (div_pos h h')
  · rw [Real.sq_sqrt (div_pos h h').le,mul_div_cancel₀ _ h'.ne']

theorem first_sqrt {n : ℕ} (hn : 3 ≤ n) :
    Play false (boardEdges n) false
      (fun S => ∃ i, bound n ≤ (score (boardEdges n \ S) i : ℝ) - score S i) :=
  first hn (bound_spec hn).1 (bound_spec hn).2.le

/-- The second player gets the same signed lower bound on two more vertices. -/
theorem second_sqrt {n : ℕ} (hn : 3 ≤ n) :
    bound n ≤ 2*(Levels.b (n+2) : ℝ) - ((n:ℝ)+1) := by
  by_contra! h
  have win : Levels.Force n false (Levels.b (n+2)) := by
    apply (first_sqrt hn).weaken
    intro S hS hs
    obtain ⟨i,hi⟩ := hs
    have eq := score_partition (sdiff_union_of_subset hS) (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h') i
    refine ⟨i,mem_univ _,?_⟩
    by_contra! bad
    have c : (n:ℝ) ≤ score S i + (Levels.b (n+2) : ℝ) := by exact_mod_cast bad
    have d : (score (boardEdges n \ S) i:ℝ) + score S i + 1 = n := by exact_mod_cast eq
    linarith
  have := Levels.step win
  omega

end Degree
