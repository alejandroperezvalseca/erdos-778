/-
Erdős #778, part (iii). At most one size per block {4k,4k+1,4k+2,4k+3},
k positive, is a strict first-player victory. The transfers by one and two
vertices are due to Malekshahian and Spiro, arXiv:2410.18304, §3.
-/
import Star.Two
import Star.Frequency
import Mathlib.Tactic.FieldSimp

open Finset Filter
open scoped Classical Topology

namespace Erdos778
open Star

theorem star_add_one {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n+1) :=
  not_first (by omega) (step_one hn h (by simp))

theorem star_add_two {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n+2) :=
  step_two hn h

theorem star_add_three {n : ℕ} (hn : 3 ≤ n) (hm : n % 4 ≠ 3) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n+3) :=
  step_three hn hm h

private theorem ordered_block {i j : ℕ} (hi : 4 ≤ i) (hij : i < j)
    (same : i / 4 = j / 4) (ai : AliceWinsStar i) (aj : AliceWinsStar j) : False := by
  have cases : j = i + 1 ∨ j = i + 2 ∨ (j = i + 3 ∧ i % 4 ≠ 3) := by omega
  rcases cases with rfl | rfl | ⟨rfl,hm⟩
  · exact star_add_one (by omega) ai aj
  · exact star_add_two (by omega) ai aj
  · exact star_add_three (by omega) hm ai aj

theorem star_block {k i j : ℕ} (hk : 1 ≤ k)
    (hi : 4*k ≤ i) (hi' : i < 4*k+4) (hj : 4*k ≤ j) (hj' : j < 4*k+4)
    (ai : AliceWinsStar i) (aj : AliceWinsStar j) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact ordered_block (by omega) h (by omega) ai aj
  · exact ordered_block (by omega) h (by omega) aj ai

theorem star_count (n : ℕ) :
    3 * n ≤ 4 * ((range n).filter (fun i => ¬ AliceWinsStar i)).card + 20 := by
  let f (i : ℕ) := if i < 4 then i else i / 4 + 4
  have bound : ((range n).filter AliceWinsStar).card ≤ (range (n / 4 + 5)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      simp only [mem_coe,mem_filter,mem_range] at hi ⊢
      unfold f
      split <;> omega
    · intro i hi j hj hf
      simp only [mem_coe,mem_filter] at hi hj
      unfold f at hf
      split at hf <;> split at hf
      · exact hf
      · omega
      · omega
      · exact star_block (k:=i/4) (by omega) (by omega) (by omega)
          (by omega) (by omega) hi.2 hj.2
  have sum := card_filter_add_card_filter_not (s:=range n) AliceWinsStar
  rw [card_range] at sum bound
  omega

private theorem density_eq (n : ℕ) :
    {i | ¬ AliceWinsStar i}.partialDensity Set.univ n =
      (((range n).filter (fun i => ¬ AliceWinsStar i)).card : ℝ) / n := by
  have h₁ : Set.Iio n = ↑(range n) := by ext; simp
  have h₂ : {i | ¬ AliceWinsStar i} ∩ Set.Iio n =
      ↑((range n).filter (fun i => ¬ AliceWinsStar i)) := by ext; simp [and_comm]
  rw [Set.partialDensity,Set.inter_univ,Set.univ_inter,h₂,h₁,
    Set.ncard_coe_finset,Set.ncard_coe_finset,card_range]

/-- A lower natural density of at least 3/4 for the second-player wins in the
    star game, strengthening the 2/3 bound of Malekshahian and Spiro. -/
theorem star_density_three_quarters :
    3 / 4 ≤ {n | ¬ AliceWinsStar n}.lowerDensity := by
  let g (n : ℕ) : ℝ := 3 / 4 - 5 / n
  have conv : Tendsto g atTop (𝓝 (3 / 4)) := by
    have hz : Tendsto (fun n : ℕ => (5:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [g] using (tendsto_const_nhds (x:=(3/4:ℝ))).sub hz
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (fun n => {i | ¬ AliceWinsStar i}.partialDensity Set.univ n) := by
    refine ⟨1,Filter.eventually_map.mpr (Eventually.of_forall (fun n => ?_))⟩
    rw [density_eq]
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (card_filter_le (range n) _).trans (card_range _).le
  rw [Set.lowerDensity,← conv.liminf_eq]
  refine Filter.liminf_le_liminf ?_ conv.isBoundedUnder_ge hb.isCoboundedUnder_ge
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [density_eq]
  have count : (3:ℝ) * n ≤ 4 * ((range n).filter (fun i => ¬ AliceWinsStar i)).card + 20 := by
    exact_mod_cast star_count n
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  dsimp only [g]
  field_simp
  linarith

end Erdos778
