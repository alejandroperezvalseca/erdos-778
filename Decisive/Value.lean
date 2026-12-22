/- Extreme values with pair-dependent bonuses, conditional on a strict
   first-player victory in the ordinary star game. -/
import Decisive.Core
import Mathlib.Basic.Real.Basic

open Finset Erdos778 Star
namespace Decisive
variable {n : ℕ} {U A B M : Edges (Fin n)} {t : Bool} {v : ℝ}
    {h : Sym2 (Fin n) → ℝ} {e : Sym2 (Fin n)}

/-- A is the opponent's share of the available edges U. -/
def lead (U A : Edges (Fin n)) (x : Fin n) : ℝ :=
  (score U x : ℝ) - 2 * score A x

/-- A strategy for one colour. Its opponent moves first iff t is true.
    One vertex witnesses the comparison against all other vertices. -/
def Bound (U : Edges (Fin n)) (t : Bool) (h : Sym2 (Fin n) → ℝ) (v : ℝ) : Prop :=
  Play false U t fun A =>
    ∃ x, ∀ y, x ≠ y → v ≤ lead U A x + lead U A y + h s(x,y)

/-- Matching bounds for the two colours. The second player gets
    the opposite signed scores and the opposite bonuses. -/
def Exact (U : Edges (Fin n)) (h : Sym2 (Fin n) → ℝ) (v : ℝ) : Prop :=
  Bound U false h v ∧ Bound U true (-h) (-v)

/-- One extremal cell e is singled out. The interval has width zero
    there, two on other incident cells and four on disjoint cells. -/
def Minimum (h : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) : Prop :=
  ∀ x y, x ≠ y → h e ≤ h s(x,y) ∧ h s(x,y) +
    (if x ∈ e then 2 else 0) + (if y ∈ e then 2 else 0) ≤ h e + 4

lemma full_lead (x : Fin n) : lead (boardEdges n) A x =
    (n : ℝ) - 1 - 2 * score A x := by
  have hx : (score (boardEdges n) x : ℝ) + 1 = n := by exact_mod_cast score_full x
  unfold lead
  linarith

lemma low_lead (l : Low A) :
    ∃ x, ∀ y, 2 ≤ lead (boardEdges n) A x + lead (boardEdges n) A y := by
  obtain ⟨x,hx,_⟩ := l
  refine ⟨x, fun y => ?_⟩
  have hy : (score A y : ℝ) + score A x + 2 ≤ n := by exact_mod_cast hx y
  rw [full_lead,full_lead]
  linarith

lemma low_first (hn : 3 ≤ n) (w : AliceWinsStar n) :
    Play false (boardEdges n) false Low := by
  apply (first_strategy n hn w false).weaken
  rintro A _ ⟨_,x,_,hx,hh,_⟩
  simp only [mem_univ,forall_const,card_univ,Fintype.card_fin] at hx hh
  exact ⟨x,hx,hh⟩

lemma erase_lead (x : Fin n) :
    lead (boardEdges n) (A.erase e) x ≤ lead (boardEdges n) A x +
      (if x ∈ e then 2 else 0) := by
  rw [full_lead,full_lead]
  by_cases he : e ∈ A
  · split
    · have l := score_insert (A.erase e) e x
      rw [insert_erase he] at l
      have l' : (score A x : ℝ) ≤ score (A.erase e) x + 1 := by exact_mod_cast l
      linarith
    · next no =>
        have eq := score_insert_of_notMem (A:=A.erase e) no
        rw [insert_erase he] at eq
        rw [eq]
        linarith
  · rw [erase_eq_of_notMem he]
    split <;> linarith

/-- Exact first-player value. The dual result (blue starts) follows
    by applying this to the opposite bonuses. -/
theorem prices (hn : 3 ≤ n) (w : AliceWinsStar n) (he : e ∈ boardEdges n)
    (lo : Minimum h e) : Exact (boardEdges n) h (2 + h e) := by
  constructor
  · apply (low_first hn w).weaken
    intro A _ l
    obtain ⟨x,hx⟩ := low_lead l
    exact ⟨x,fun y hy => add_le_add (hx y) (lo x y hy).1⟩
  · apply (prescribe hn w he).weaken
    intro A _ l
    obtain ⟨x,hx⟩ := low_lead l
    refine ⟨x,fun y hy => ?_⟩
    rw [Pi.neg_apply]
    linarith only [hx y, erase_lead (A:=A) (e:=e) x,
      erase_lead (A:=A) (e:=e) y, (lo x y hy).2]

end Decisive
