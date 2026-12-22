/- The response is chosen before the next ordinary attack.
Energy may also be spent on a separate game on the same board. -/
import Exponential.Charge

open Finset Erdos778 Star Degree Real
noncomputable section
namespace PrefixGame.ExpLayer

variable {n : ℕ} {U V : Edges (Fin n)} {x : Fin n → ℝ} {e f : Sym2 (Fin n)}
    {z d b : ℝ}

theorem mul_response (he : e ∈ U) (x : Fin n → ℝ) (z : ℝ) :
    weight z (U.erase e) (away x e) =
      Levels.Weights.update (weight z U x) e (exp (-z-z^2/2)) := by
  ext i
  simp only [weight, Levels.Weights.update, away]
  rw [score_after he]
  by_cases h : i ∈ e
  · simp only [bit,h,ite_true, ←exp_add]
    congr 1
    ring
  · simp [bit,h]

theorem mul_attack (hf : f ∈ U) (x : Fin n → ℝ) (z : ℝ) :
    weight z (U.erase f) (take x f) =
      Levels.Weights.update (weight z U x) f (exp (z-z^2/2)) := by
  ext i
  simp only [weight, Levels.Weights.update, take]
  rw [score_after hf]
  by_cases h : i ∈ f
  · simp only [bit,h,ite_true, ←exp_add]
    congr 1
    ring
  · simp [bit,h]

theorem multipliers (hz : 0 ≤ z) :
    exp (-z - z^2/2) ≤ 1 ∧ exp (-z - z^2/2) + exp (z - z^2/2) ≤ 2 := by
  constructor
  · rw [exp_le_one_iff]
    nlinarith
  · have h := cosh_le_exp_half_sq z
    rw [cosh_eq] at h
    rw [exp_sub,exp_sub,←add_div,div_le_iff₀ (exp_pos _)]
    linarith

structure Ready (d z b : ℝ) (U : Edges (Fin n)) (x : Fin n → ℝ) : Prop where
  le : ∀ i, x i ≤ d
  mass : ∑ i, weight z U x i ≤ b
  next : ∀ f ∈ U, allowed d x f →
    ∑ i, weight z (U.erase f) (take x f) i ≤ b

theorem Ready.shrink (h : Ready d z b U x) (sub : V ⊆ U) : Ready d z b V x := by
  refine ⟨h.le, (sum_le_sum (fun i _ => mono sub x z i)).trans h.mass, ?_⟩
  intro f hf g
  exact (sum_le_sum (fun i _ => mono (erase_subset_erase f sub) _ _ i)).trans (h.next f (sub hf) g)

theorem Ready.spend (h : Ready d z b U x) (hz : 0 ≤ z)
    (hf : f ∈ U) (bad : ¬allowed d x f) :
    Ready d z (b-credit z d) (U.erase f) x := by
  refine ⟨h.le,le_sub_iff_add_le.mpr ((drop hz hf bad).trans h.mass),?_⟩
  intro e he g
  exact le_sub_iff_add_le.mpr ((paid hz hf bad g).trans (h.next e (mem_erase.mp he).2 g))

theorem Ready.nonneg (h : Ready d z b U x) : 0 ≤ b :=
  le_trans (sum_nonneg (fun _ _ => (exp_pos _).le)) h.mass

theorem allowed_le (h : ∀ i, x i ≤ d) (p : allowed d x f) (i : Fin n) : take x f i ≤ d := by
  unfold take bit
  split
  · exact p i ‹_›
  · simpa using h i

theorem reply (hz : 0 ≤ z) (le : ∀ i, x i ≤ d)
    (mass : ∑ i, weight z U x i ≤ b) (ne : U.Nonempty) :
    ∃ e ∈ U, ∃ y : Fin n → ℝ, Ready d z b (U.erase e) y ∧
      ∀ i, x i - bit e i ≤ y i := by
  classical
  by_cases h : (U.filter (allowed d x)).Nonempty
  · obtain ⟨e,he,best⟩ := exists_max_image _ (Levels.Weights.mass (weight z U x)) h
    have mem := (mem_filter.mp he).1
    have ok := (mem_filter.mp he).2
    have nw : ∀ i, 0 ≤ weight z U x i := fun i => (exp_pos _).le
    obtain ⟨h₁,h₂⟩ := multipliers hz
    refine ⟨e,mem,away x e,⟨?_,?_,?_⟩,fun i => le_rfl⟩
    · intro i
      unfold away
      exact (sub_le_self _ (by unfold bit; split <;> norm_num)).trans (le i)
    · rw [mul_response mem]
      exact (Levels.Weights.loss nw h₁ e).trans mass
    · intro f hf p
      have pf : allowed d x f := by
        intro i hi
        by_cases ie : i ∈ e
        · exact ok i ie
        · simpa [away,bit,ie] using p i hi
      have g := best f (mem_filter.mpr ⟨(mem_erase.mp hf).2,pf⟩)
      rw [mul_attack hf,mul_response mem]
      exact (Levels.Weights.balanced nw (exp_pos _).le h₁ h₂ g).trans mass
  · obtain ⟨e,he⟩ := ne
    refine ⟨e,he,x,⟨le,(sum_le_sum (fun i _ => mono (erase_subset _ _) _ _ i)).trans mass,?_⟩,?_⟩
    · intro f hf p
      exact (h ⟨f,mem_filter.mpr ⟨(mem_erase.mp hf).2,p⟩⟩).elim
    · intro i
      exact sub_le_self _ (by unfold bit; split <;> norm_num)

end PrefixGame.ExpLayer
