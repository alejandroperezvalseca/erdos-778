/- Keeping the leading row sums under control, even when rows
   appear or run out of free edges. -/
import Degree.Variance

open Finset
noncomputable section
namespace Centers

def harm (n : ℕ) : ℝ := ∑ i ∈ range n, (↑i + 1 : ℝ)⁻¹

def bound (C : ℝ) (n k : ℕ) : ℝ :=
  2*C+1 + (C+1)*(harm n - harm (k-1))

def budget (C : ℝ) (n k : ℕ) : ℝ := k * bound C n k

variable {C : ℝ} {n k : ℕ}

theorem harm_step (j : ℕ) : harm (j+1) = harm j + (↑j + 1 : ℝ)⁻¹ := by
  simp [harm,sum_range_succ]

theorem harm_mono : Monotone harm := by
  apply monotone_nat_of_le_succ
  intro i
  rw [harm_step]
  exact le_add_of_nonneg_right (by positivity)

theorem base (hc : 0 ≤ C) (h : k ≤ n) : 2*C+1 ≤ bound C n k := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (harm_mono (by omega)))

theorem budget_step (C : ℝ) (n : ℕ) (hk : k ≠ 0) :
    budget C n k = k * bound C n (k+1) + (C+1) := by
  cases k with
  | zero => contradiction
  | succ k =>
    unfold budget bound
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,harm_step k]
    push_cast
    have eq : ((k:ℝ)+1) * ((k:ℝ)+1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linarith only [congrArg (fun z : ℝ => (C+1)*z) eq]

theorem budget_le (hc : 0 ≤ C) (h : k+1 ≤ n) :
    budget C n k ≤ budget C n (k+1) := by
  have b := base hc h
  by_cases hk : k = 0
  · subst k
    simp [budget]
    linarith
  rw [budget_step C n hk,budget]
  push_cast
  linarith

theorem budget_mono (hc : 0 ≤ C) {j : ℕ} (hj : j ≤ k) (h : k ≤ n) :
    budget C n j ≤ budget C n k := by
  induction hj with
  | refl => exact le_rfl
  | step h' ih => exact le_trans (ih (by omega)) (budget_le hc h)

theorem pay (hc : 0 ≤ C) (hk : k ≠ 0) {s v : ℝ}
    (comp : s ≤ k * (v+C))
    (big : v+s ≤ budget C n (k+1)) :
    s+1 ≤ budget C n k := by
  rw [budget_step _ _ hk]
  unfold budget at big
  push_cast at big
  have hC := mul_nonneg (show (0:ℝ) ≤ k by positivity) hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
  have m := mul_le_mul_of_nonneg_left big (show (0:ℝ) ≤ k by positivity)
  linarith

variable {V : Type*} {R S : Finset V} {u u' : V → ℝ}

def Good (C : ℝ) (n : ℕ) (R : Finset V) (u : V → ℝ) : Prop :=
  ∀ T ⊆ R, ∑ x ∈ T, u x ≤ budget C n T.card

theorem Good.zero (hc : 0 ≤ C) (size : R.card ≤ n) :
    Good C n R (fun _ => 0) := by
  intro T sub
  have le := budget_mono (j:=0) hc (Nat.zero_le T.card) ((card_le_card sub).trans size)
  simpa [budget] using le

theorem Good.single (h : Good C n R u) {i : V} (hi : i ∈ R) :
    u i ≤ bound C n 1 := by
  simpa [budget] using h {i} (singleton_subset_iff.mpr hi)

theorem Good.restrict (h : Good C n R u) (sub : S ⊆ R) (le : ∀ i ∈ S, u' i ≤ u i) :
    Good C n S u' := by
  intro T hT
  exact (sum_le_sum (fun i hi => le i (hT hi))).trans (h T (hT.trans sub))

theorem Good.extend (hc : 0 ≤ C) (h : Good C n R u) (size : S.card ≤ n)
    (le : ∀ i ∈ S, i ∈ R ∧ u' i ≤ u i ∨ u' i ≤ 0) :
    Good C n S u' := by
  intro T hT
  let A := T.filter (fun i => 0 < u' i)
  have sub : A ⊆ T := filter_subset _ _
  have subR : A ⊆ R := by
    intro i hi
    have p := mem_filter.mp hi
    exact ((le i (hT p.1)).resolve_right (not_le.mpr p.2)).1
  have sm : ∑ i ∈ A, u' i ≤ ∑ i ∈ A, u i := by
    apply sum_le_sum
    intro i hi
    have p := mem_filter.mp hi
    exact ((le i (hT p.1)).resolve_right (not_le.mpr p.2)).2
  have lt : ∑ i ∈ T, u' i ≤ ∑ i ∈ A, u' i := by
    apply sum_le_sum_of_subset_of_nonpos sub
    intro i hi hn
    exact le_of_not_gt (fun hp => hn (mem_filter.mpr ⟨hi,hp⟩))
  exact lt.trans (sm.trans ((h _ subR).trans (budget_mono hc (card_le_card sub)
    ((card_le_card hT).trans size))))

theorem Good.round [DecidableEq V] (hc : 0 ≤ C) (h : Good C n R u) (size : R.card ≤ n)
    (delta : ∀ T ⊆ R, ∑ i ∈ T, u' i ≤ (∑ i ∈ T, u i)+1)
    (greedy : ∀ T ⊆ R, (∑ i ∈ T, u i) < ∑ i ∈ T, u' i →
      (∀ i ∈ T, u i ≤ 2*C) ∨ ∃ j ∈ R, j ∉ T ∧ ∀ i ∈ T, u i ≤ u j+C) :
    Good C n R u' := by
  intro T sub
  by_cases lo : ∑ i ∈ T, u' i ≤ ∑ i ∈ T, u i
  · exact lo.trans (h _ sub)
  have pos : 0 < T.card := by
    by_contra! hT
    have := card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    simp [this] at lo
  apply le_trans (delta T sub)
  rcases greedy T sub (not_le.mp lo) with cheap | ⟨j,hj,out,comp⟩
  · have aux := sum_le_sum cheap
    rw [sum_const,nsmul_eq_mul] at aux
    have lo1 := base hc ((card_le_card sub).trans size)
    have one : (1:ℝ) ≤ T.card := by exact_mod_cast pos
    unfold budget
    nlinarith
  · have big := h (insert j T) (insert_subset hj sub)
    rw [sum_insert out,card_insert_of_notMem out] at big
    apply pay hc pos.ne' _ big
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum comp

end Centers
