/-
An edge is its set of endpoints. Each row of the game is a vertex, and
each column offers a choice between two edges. A blank is allowed if the
number of edges is odd.
-/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
namespace Fixed
variable {n p : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev Sub (n : ℕ) := Finset (V n)

def hit (e : Sub n) (i : V n) : ℕ := if i ∈ e then 1 else 0
def both (e : Sub n) (i j : V n) : ℕ := if i ∈ e ∧ j ∈ e then 1 else 0

/-- Two lists of endpoints. Together they enumerate all edges once.
A single unpaired edge can be put on the left with a blank on the right. -/
structure Table (n p : ℕ) where
  l : Fin p → Sub n
  r : Fin p → Sub n
  sizeL : ∀ k, (l k).card = 2
  sizeR : ∀ k, (r k).card = 2 ∨ (r k).card = 0
  blanks : (∑ k, if r k = ∅ then 1 else 0 : ℕ) ≤ 1
  covers : ∀ i j, i ≠ j → ∑ k, (both (l k) i j + both (r k) i j) = 1

variable (T : Table n p)

def Table.plus (k : Fin p) (b : Bool) : Sub n :=
  if b then T.l k \ T.r k else T.r k \ T.l k

def Table.support (k : Fin p) := T.plus k true ∪ T.plus k false
def Table.mask (i : V n) := univ.filter (fun k => i ∈ T.support k)
def Table.d (i : V n) := (T.mask i).card
def Table.gains (i : V n) (f : Fin p → Bool) :=
  (univ.filter (fun k => i ∈ T.plus k (f k))).card
def Table.diff (i : V n) (f : Fin p → Bool) : ℤ :=
  2 * (T.gains i f : ℤ) - T.d i

/-- Every transversal gives the second player at least a draw.
The sign of a blank is harmless by monotonicity. -/
def Table.Wins : Prop := ∀ f : Fin p → Bool, ∀ i, ∃ j, T.diff i f + T.diff j f ≤ 0
def HasPairing (n : ℕ) : Prop := ∃ p, ∃ T : Table n p, T.Wins

namespace Table
variable {T}
@[simp] theorem mem_mask {i : V n} {k : Fin p} : k ∈ T.mask i ↔ i ∈ T.support k := by
  simp [mask]

theorem plus_subset (T : Table n p) (k : Fin p) (b : Bool) :
    T.plus k b ⊆ T.support k := by
  cases b <;> simp [support]

theorem separated (T : Table n p) (k : Fin p) (b : Bool) :
    Disjoint (T.plus k b) (T.plus k (!b)) := by
  cases b <;> simp [plus, disjoint_left] <;> grind

theorem sides (T : Table n p) (k : Fin p) (b : Bool) :
    T.plus k b ∪ T.plus k (!b) = T.support k := by
  cases b <;> simp [support,union_comm]

theorem hit_sum (e : Sub n) : ∑ i, hit e i = e.card := by
  simp [hit]

theorem both_sum {e : Sub n} (he : e.card = 2 ∨ e.card = 0) (i : V n) :
    ∑ j ∈ univ.erase i, both e i j = hit e i := by
  by_cases hi : i ∈ e
  · have ec : e.card = 2 := he.resolve_right (by have := card_pos.mpr ⟨i,hi⟩; omega)
    simp only [both, hi, true_and, hit, ↓reduceIte, sum_boole, Nat.cast_id]
    have eq : ((univ.erase i).filter (· ∈ e)) = e.erase i := by ext; simp
    rw [eq,card_erase_of_mem hi,ec]
  · simp [both,hit,hi]

theorem count_inc (T : Table n p) (i : V n) :
    (∑ k, (hit (T.l k) i + hit (T.r k) i)) + 1 = n := by
  have hh : ∑ j ∈ univ.erase i, ∑ k, (both (T.l k) i j + both (T.r k) i j) = n - 1 := by
    rw [sum_const_nat (m:=1) (fun j hj => T.covers i j (mem_erase.mp hj).1.symm)]
    simp
  rw [sum_comm] at hh
  have sc : ∀ k, (∑ j ∈ univ.erase i, (both (T.l k) i j + both (T.r k) i j)) =
      hit (T.l k) i + hit (T.r k) i := fun k => by
    rw [sum_add_distrib, both_sum (.inl (T.sizeL k)), both_sum (T.sizeR k)]
  simp_rw [sc] at hh
  have := i.isLt
  omega

theorem d_sum (T : Table n p) (i : V n) : ∑ k, hit (T.support k) i = T.d i := by
  simp [d,mask,hit]

theorem parity (T : Table n p) (i : V n) : ∃ t, T.d i + 2*t+1 = n := by
  refine ⟨∑ k, hit (T.l k ∩ T.r k) i, ?_⟩
  rw [← T.d_sum, mul_sum, ← sum_add_distrib]
  refine Eq.trans ?_ (T.count_inc i)
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases h : i ∈ T.l k <;> by_cases g : i ∈ T.r k <;> simp [support,plus,hit,h,g]

end Table
end Fixed
