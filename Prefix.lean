/- The bound at all scales. Taking r minimal with T ≤ 16^r,
   L = 2 + H_n and D minimal with D^4 ≥ 128(L+1) gives
   O((T log n)^(1/4) + log(T+1) log n). -/
import Prefix.Recurse

open Finset Erdos778 Star Degree Centers
noncomputable section
namespace PrefixGame

variable {n j T S D r : ℕ} {U : Edges (Fin n)} {B d L : ℝ}
    {x : Fin n → ℝ}

theorem Safe.fewer (h : Safe B T U x) (le : S ≤ T) : Safe B S U x := by
  induction S generalizing T U x with
  | zero => trivial
  | succ k ih =>
    cases T with
    | zero => omega
    | succ t =>
      rw [Safe] at h ⊢
      intro V sub f hf
      obtain ⟨b,next⟩ := h V sub f hf
      refine ⟨b,fun ne => ?_⟩
      obtain ⟨e,he,h'⟩ := next ne
      exact ⟨e,he,ih h' (by omega)⟩

def height (n : ℕ) : ℝ := 2 + harm n

def scale (n D r : ℕ) : ℝ := 6 * (D:ℝ) * 2^r + r * (height n - 1)

lemma height_le (n : ℕ) : 1 ≤ height n := by
  have hn : 0 ≤ harm n := by
    unfold harm
    exact sum_nonneg (fun _ _ => by positivity)
  unfold height
  linarith

lemma scale_nn (n D r : ℕ) : 0 ≤ scale n D r := by
  have le : 0 ≤ height n - 1 := sub_nonneg.mpr (height_le n)
  unfold scale
  positivity

lemma simplify_bound (n : ℕ) (d : ℝ) :
    bound (d / height n) n 1 = d + height n - 1 := by
  have h : 0 < height n := lt_of_lt_of_le zero_lt_one (height_le _)
  have hz : harm (1-1) = 0 := by simp [harm]
  have hx : harm n = height n - 2 := by unfold height; ring
  unfold bound
  rw [hz,hx]
  field_simp
  ring

lemma scale_step (n D r : ℕ) :
    scale n D (r+1) = total (↑(D * 2^(r+1)) : ℝ) (height n) (scale n D r) n := by
  unfold total
  rw [simplify_bound]
  unfold scale
  push_cast
  ring

lemma scale_cost (hd : 128*(L+1) ≤ (D:ℝ)^4) (r : ℕ) :
    8*(L+1)*(↑(16^(r+1) : ℕ) : ℝ)^2 ≤
      (↑(16^r : ℕ) : ℝ) * (↑(D*2^(r+1)) : ℝ)^4 := by
  push_cast
  have h : ((2:ℝ)^r)^4 = 16^r := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have h' : ((2:ℝ)^(r+1))^4 = 16 * 16^r := by
    rw [pow_succ (2:ℝ) r,mul_pow,h]
    ring
  rw [mul_pow (D:ℝ),h',pow_succ]
  calc
    _ = (16:ℝ)^r * (128*(L+1)*(16 * 16^r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
      (by positivity)

/-- The prefix bound holds after arbitrary deletions between moves. -/
theorem scales (hD : 0 < D) (hd : 128*(height n + 1) ≤ (D:ℝ)^4)
    (sub : U ⊆ boardEdges n) (init : ∀ i, x i ≤ 0) (r : ℕ) :
    Safe (scale n D r) (16^r) U x := by
  induction r generalizing x with
  | zero =>
    rw [pow_zero]
    change Safe _ (Nat.succ 0) U x
    rw [Safe]
    intro V _ f _
    constructor
    · intro i
      have hh : (1:ℝ) ≤ D := by exact_mod_cast hD
      have hb : bit f i ≤ 1 := by unfold bit; split <;> norm_num
      simp only [scale,pow_zero,Nat.cast_zero,zero_mul,add_zero,mul_one]
      linarith only [init i,hh,hb]
    · rintro ⟨e,he⟩
      exact ⟨e,he,trivial⟩
  | succ r ih =>
    rw [scale_step]
    exact recurse (by positivity) (height_le n) (scale_nn n D r)
      (scale_cost hd r) sub (ih (x:=fun _ => 0) (fun _ => le_rfl)) init

/-- The game on any subgraph of K_n, with no passes. -/
theorem max_degree (hD : 0 < D) (hd : 128*(height n + 1) ≤ (D:ℝ)^4)
    (sub : U ⊆ boardEdges n) (init : ∀ i, x i ≤ 0) (time : T ≤ 16^r) :
    Protect (scale n D r) T U x :=
  ((scales hD hd sub init r).fewer time).protect

end PrefixGame
