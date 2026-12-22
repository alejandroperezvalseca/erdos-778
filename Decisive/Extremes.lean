/- Extreme vertices when the two strategies on the reduced board meet. -/
import Decisive.Offsets

open Finset Erdos778 Star
namespace Decisive
variable {n : ℕ} {M A B : Edges (Fin n)} {t : Bool}

/-- The maximum and the minimum are attained on the deleted matching.
    Every vertex off the matching is strictly between them. -/
structure Extremes (M A : Edges (Fin n)) (x z : Fin n) : Prop where
  high : score M x = 1
  low : score M z = 1
  distinct : x ≠ z
  tie : lead (boardEdges n \ M) A x + lead (boardEdges n \ M) A z = 0
  above : ∀ i, lead (boardEdges n \ M) A i + (1 - (score M i : ℝ)) ≤
    lead (boardEdges n \ M) A x
  below : ∀ i, lead (boardEdges n \ M) A z + (1 - (score M i : ℝ)) ≤
    lead (boardEdges n \ M) A i

theorem extremes (sub : M ⊆ boardEdges n) (deg : ∀ i, score M i ≤ 1)
    (miss : ∃ i, score M i = 0) (eq : A ∪ B = boardEdges n \ M) (hd : Disjoint A B)
    (ha : Low A) (hb : Low B) : ∃ x z, Extremes M A x z := by
  obtain ⟨x,hx⟩ := low_lead ha
  obtain ⟨z,hz⟩ := low_lead hb
  have bnd (i : Fin n) : (score M i : ℝ) ≤ 1 := by exact_mod_cast deg i
  simp_rw [lead_deleted sub] at hx hz
  simp_rw [lead_opposite eq hd] at hz
  have dx : (score M x : ℝ) = 1 := by linarith only [hx z,hz x,bnd x,bnd z]
  have dz : (score M z : ℝ) = 1 := by linarith only [hx z,hz x,bnd x,bnd z]
  have tie : lead (boardEdges n \ M) A x + lead (boardEdges n \ M) A z = 0 := by
    linarith only [hx z,hz x,dx,dz]
  refine ⟨x,z,by exact_mod_cast dx,by exact_mod_cast dz,?_,tie,?_,?_⟩
  · intro ex
    subst z
    obtain ⟨i,hi⟩ := miss
    have d0 : (score M i : ℝ) = 0 := by exact_mod_cast hi
    linarith only [hx i,hz i,dx,d0]
  · intro i
    linarith only [hz i,dz,tie]
  · intro i
    linarith only [hx i,dx,tie]

/-- Any extra property that can be forced together with the low-degree
    bound also occurs with both extremes on the matching. -/
theorem conditional_extremes (hn : 3 ≤ n) (w : AliceWinsStar n)
    (sub : M ⊆ boardEdges n) (hm : M.Nonempty) (deg : ∀ i, score M i ≤ 1)
    (miss : ∃ i, score M i = 0) {P : Edges (Fin n) → Prop}
    (plan : Play false (boardEdges n \ M) t fun A => P A ∧ Low A) :
    ∃ A ⊆ boardEdges n \ M, P A ∧ ∃ x z, Extremes M A x z := by
  obtain ⟨A,B,eq,hd,⟨hp,ha⟩,hb⟩ :=
    plan.duel (low_deleted hn w sub hm (!t)) (by cases t <;> decide)
  exact ⟨A,by rw [← eq]; exact subset_union_left,hp,extremes sub deg miss eq hd ha hb⟩

end Decisive
