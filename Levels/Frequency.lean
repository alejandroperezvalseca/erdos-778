/- Only a sparse set of sizes can admit the early choice of a target. -/
import Levels.Upper
import Levels.Jumps

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Levels

def error (N : ℕ) : ℝ := √(2 * (N+1 : ℝ) * log (N+2))

theorem jumps_bound (N : ℕ) :
    ((jumps N).card : ℝ) ≤ 1/2 + error N := by
  have count : ((jumps N).card : ℝ) + N ≤ (b (N+1) : ℝ) + b (N+2) :=
    by exact_mod_cast jumps_count N
  have h₁ := upper (n:=N+1) (by omega)
  have h₂ := upper (n:=N+2) (by omega)
  push_cast at h₁ h₂
  rw [show (N+2 : ℝ) - 1 = N+1 by ring] at h₂
  rw [add_sub_cancel_right] at h₁
  have hlog : 0 ≤ log (N+1) := log_nonneg (by simp)
  have hr : √(2 * (N : ℝ) * log (N+1)) ≤ error N := by
    unfold error
    apply sqrt_le_sqrt
    gcongr <;> first | positivity | linarith
  unfold error at *
  linarith

theorem early_bound (t N : ℕ) :
    ((earlySizes t N).card : ℝ) ≤ 2*t + (t+1 : ℝ)*(1/2 + error N) := by
  have h : ((earlySizes t N).card : ℝ) ≤ 2*t + (t+1 : ℝ)*(jumps N).card :=
    by exact_mod_cast early_count t N
  exact h.trans (by gcongr; exact jumps_bound N)

theorem error_small : Tendsto (fun N : ℕ => error N / N) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun N : ℕ => log (N+2) / N) atTop (𝓝 0) := by
    have hc : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (f:=fun N : ℕ => (N:ℝ)) (by intro n; linarith)
        tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hc
  have h₂ : Tendsto (fun N : ℕ => 1 + (1:ℝ) / N) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ => (1:ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add h
  have h₃ : Tendsto (fun N : ℕ => Real.sqrt (2*(1+1/(N:ℝ))*(log (N+2) / N)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto _).comp ((h₂.const_mul (2:ℝ)).mul h₁)
  apply h₃.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hn : 0 ≤ 2 * (N+1 : ℝ) * log (N+2) :=
    mul_nonneg (by positivity) (log_nonneg (by linarith))
  rw [show 2*(1+1/(N:ℝ))*(log (N+2)/N) =
      2 * (N+1 : ℝ) * log (N+2) / (N:ℝ)^2 by field_simp,
    sqrt_div hn,sqrt_sq hp.le]
  rfl

theorem early_sparse (t : ℕ) :
    Tendsto (fun N : ℕ => ((earlySizes t N).card : ℝ) / N) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (2*t + (t+1 : ℝ)*(1/2 + error N))/N) atTop (𝓝 0) := by
    have h0 (a : ℝ) : Tendsto (fun N : ℕ => a / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_div,mul_div_assoc,add_zero,mul_zero] using
      (h0 (2*t)).add (((h0 (1/2)).add error_small).const_mul (t+1 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun N => by positivity) (fun N => div_le_div_of_nonneg_right (early_bound t N) (by positivity))

end Levels
