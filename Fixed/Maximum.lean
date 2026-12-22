/- The maximum row size M is at most four. The remaining small possibilities
are dealt with using the same counting inequalities. -/
import Fixed.Internal

open Finset
namespace Fixed.Table

variable {n p : ℕ} {T : Table n p} {i : V n}

theorem upper (mx : ∀ j, T.d j ≤ T.d i) : 2*p + 2*T.D ≤ n * T.d i := by
  rw [← T.total_d]
  have h := sum_le_sum (s:=univ) (fun j _ => mx j)
  simpa using h

theorem uniform (mx : ∀ j, T.d j ≤ T.d i) (h : n * T.d i ≤ 2*p+2*T.D) :
    ∀ j, T.d j = T.d i := by
  intro j
  by_contra hn
  have hh : ∑ x, T.d x < ∑ _ : V n, T.d i :=
    sum_lt_sum (fun x _ => mx x) ⟨j,mem_univ _,lt_of_le_of_ne (mx j) hn⟩
  rw [T.total_d] at hh
  simp at hh
  omega

theorem nbound (mx : ∀ j, T.d j ≤ T.d i) : n ≤ 2*T.d i + 1 := by
  have he := T.edge_count
  have hh := upper mx
  have np := i.isLt
  have h : n * (n-1) ≤ n * (2*T.d i) := by
    rw [mul_left_comm n 2]
    omega
  have := Nat.le_of_mul_le_mul_left h (by omega)
  omega

namespace Obstruction
variable (o : T.Obstruction i)

theorem lower : (o.Q.card+1)*T.d i ≤ 2*p + 2*T.D := by
  rw [← T.total_d,←card_insert_of_notMem o.avoids]
  have h : ∀ j ∈ insert i o.Q, T.d j = T.d i := by
    intro j hj
    rcases mem_insert.mp hj with h|h
    · rw [h]
    · exact o.sizes h
  rw [←sum_const_nat h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

include o in
theorem small (mx : ∀ j, T.d j ≤ T.d i) : T.d i ≤ 4 := by
  have h := o.coarse
  have hq := o.two
  have he := o.excluded
  have hn := nbound mx
  have hl := o.large
  have bound : T.d i * o.Q.card + 4 ≤ 3*T.d i + 3*o.Q.card := by
    rw [mul_comm]
    omega
  by_contra! h5
  have h6 : 6 ≤ o.Q.card := by omega
  nlinarith

end Obstruction

theorem J_le (T : Table n p) (j : V n) : T.J j ≤ T.K j := by
  apply sum_le_sum
  intro k _
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem some_positive {f : V n → ℕ} (h : 0 < ∑ x, f x) : ∃ j, 1 ≤ f j := by
  by_contra! he
  have hz : ∀ x, f x = 0 := fun x => by have := he x; omega
  simp [hz] at h

theorem possible (w : T.Wins) (hn : 2 ≤ n) (mx : ∀ j, T.d j ≤ T.d i) :
    (n = 3 ∧ T.d i = 2) ∨ (n = 4 ∧ T.d i = 3) ∨ n = 5 ∨
    (n = 6 ∧ T.d i = 3) ∨ (n = 7 ∧ T.d i = 4) ∨ (n = 9 ∧ T.d i = 4) := by
  have hn' := nbound mx
  obtain ⟨t,ht⟩ := T.parity i
  obtain ⟨o⟩ := T.obstruction w (by omega) mx
  have := o.small mx
  have := o.excluded
  have := o.two
  omega

end Fixed.Table
