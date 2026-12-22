/- Finite prefix upper bound. P can move first or after a free move by Q. -/
import Centers.Strategy

open Finset Erdos778 Star Degree
noncomputable section
namespace Centers

/-- Stopping at any prefix up to T. The argument K is a
    real upper bound on the number of activated vertices. The formula
    for ceiling takes the integer part of K. -/
theorem from_subgraph {n T d : ℕ} {L K η : ℝ} (hd : 0 < d)
    (hL : 1 ≤ L) (hη : 0 < η) (h1 : η < 1)
    (hk : 2*(L+1)*T ≤ K*(d:ℝ)^2)
    {U : Edges (Fin n)} (sub : U ⊆ boardEdges n)
    {x : Fin n → ℝ} (hx : ∀ i, x i ≤ 0) :
    Protect (ceiling d L K η n) T U x := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine protect hd' hL hη h1 T (j:=0) (by simpa using hk) sub (Record.init d hd hL sub)
    (s:=Special.empty n) ?_ ?_
  · rw [Record.blank_active hd']
    exact Special.init _ _
  · constructor
    intro i
    simpa [Record.blank,Special.empty,Special.net,score] using hx i

/-- Integer K obtained by rounding the energy bound down. -/
theorem prefix_bound {n T d : ℕ} {L η : ℝ} (hd : 0 < d)
    (hL : 1 ≤ L) (hη : 0 < η) (h1 : η < 1) :
    Protect (ceiling d L (2*(L+1)*T/(d:ℝ)^2) η n) T (boardEdges n) (fun _ => 0) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hk : 2*(L+1)*T ≤ 2*(L+1)*T/(d:ℝ)^2*(d:ℝ)^2 := by
    rw [div_mul_cancel₀ _ (by positivity)]
  exact from_subgraph hd hL hη h1 hk (Subset.refl _) (fun _ => le_rfl)

end Centers
