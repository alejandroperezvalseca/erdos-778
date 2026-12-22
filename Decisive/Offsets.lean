/- Vertex-dependent initial scores. -/
import Decisive.Deleted

open Finset Erdos778 Star
namespace Decisive
variable {n : ℕ} {u : Fin n → ℝ} {a b : Fin n} {M : Edges (Fin n)}

def pairs (u : Fin n → ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun x y => u x + u y,fun _ _ => add_comm _ _⟩

@[simp] theorem pairs_mk (u : Fin n → ℝ) (x y : Fin n) : pairs u s(x,y) = u x + u y := rfl

theorem pairs_minimum (ne : a ≠ b) (ha : ∀ i, u a ≤ u i)
    (hb : ∀ i, a ≠ i → u b ≤ u i) (span : ∀ i, u i ≤ u a + 2) :
    Minimum (pairs u) s(a,b) := by
  intro x y hxy
  rw [pairs_mk,pairs_mk]
  by_cases xa : x = a
  · subst x
    refine ⟨by linarith [hb y hxy],?_⟩
    by_cases yb : y = b
    · subst y
      simp only [Sym2.mem_iff, true_or, or_true, ite_true]
      linarith
    · simp [Ne.symm hxy,yb]
      linarith [span y,ha b]
  by_cases ya : y = a
  · subst y
    refine ⟨by linarith [hb x hxy.symm],?_⟩
    by_cases xb : x = b
    · subst x
      simp only [Sym2.mem_iff, true_or, or_true, ite_true]
      linarith
    · simp [hxy,xb]
      linarith [span x,ha b]
  refine ⟨by linarith [ha x,hb y (Ne.symm ya)],?_⟩
  by_cases xb : x = b
  · subst x
    simp [ya,ne.symm,hxy.symm]
    linarith [span y]
  by_cases yb : y = b
  · subst y
    simp [xa,xb,ne.symm]
    linarith [span x]
  simp [xa,ya,xb,yb]
  linarith [span x,span y,ha b]

theorem offsets (hn : 3 ≤ n) (w : AliceWinsStar n) (ne : a ≠ b)
    (ha : ∀ i, u a ≤ u i) (hb : ∀ i, a ≠ i → u b ≤ u i)
    (span : ∀ i, u i ≤ u a + 2) :
    Exact (boardEdges n) (pairs u) (2 + (u a + u b)) := by
  have he : s(a,b) ∈ boardEdges n := by
    rw [← board_univ]
    exact mem_board.mpr ⟨mem_univ _,mem_univ _,ne⟩
  exact prices hn w he (pairs_minimum ne ha hb span)

theorem matching (hn : 3 ≤ n) (w : AliceWinsStar n)
    (sub : M ⊆ boardEdges n) (hm : M.Nonempty)
    (budget : ∀ x, (score M x : ℝ) + |u x| ≤ 1) :
    Exact (boardEdges n \ M) (pairs u) 0 ∧ Exact (boardEdges n \ M) (-(pairs u)) 0 := by
  apply deleted hn w sub hm
  intro i j _
  rw [pairs_mk]
  linarith only [budget i,budget j,abs_add_le (u i) (u j)]

end Decisive
