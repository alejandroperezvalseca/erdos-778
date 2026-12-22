/- One-sided discrepancy with exponential activation.
   exp(z*(d-1))*(exp(z^2/2)-1) pays for one forwarded attack. -/
import Exponential.Reply

open Finset Erdos778 Star Degree Real Centers
noncomputable section
namespace PrefixGame
namespace ExpLayer

variable {n T S : ℕ} {U V : Edges (Fin n)} {x y t : Fin n → ℝ} {e f : Sym2 (Fin n)}
    {z d b B : ℝ}

theorem init (hz : 0 ≤ z) (hd : 0 ≤ d) (sub : U ⊆ boardEdges n) :
    Ready d z (price n z) U (fun _ => 0) := by
  have sm (V : Edges (Fin n)) (sv : V ⊆ boardEdges n) (y : Fin n → ℝ)
      (h : ∀ i, y i ≤ 1) : ∑ i, weight z V y i ≤ price n z := by
    calc
      _ ≤ ∑ _ : Fin n, exp (z + (n:ℝ)*z^2/2) := by
        apply sum_le_sum
        intro i _
        have p := score_mono sv i
        have h₀ := Star.score_full i
        have c : (score V i : ℝ) ≤ n := by exact_mod_cast (show score V i ≤ n by omega)
        rw [weight,exp_le_exp]
        apply add_le_add (mul_le_of_le_one_right hz (h i))
        gcongr
      _ = _ := by simp [price]
  refine ⟨fun _ => hd,sm U sub _ (fun _ => zero_le_one),?_⟩
  intro f hf _
  refine sm _ ((erase_subset _ _).trans sub) _ ?_
  intro i
  unfold take bit
  split <;> norm_num

structure Frame (d z b B : ℝ) (S : ℕ) (U : Edges (Fin n)) (x y t : Fin n → ℝ) : Prop where
  head : Ready d z b U t
  cash : b ≤ S * credit z d
  tail : Safe B S U y
  cap : ∀ i, y i ≤ B
  over : ∀ i, x i ≤ t i + y i

theorem Frame.safe (h : Frame d z b B S U x y t) (hz : 0 < z) (fuel : ℕ) :
    Safe (d+B) fuel U x := by
  induction fuel generalizing U y x t S b with
  | zero => trivial
  | succ k ih =>
    rw [Safe]
    intro V sub f hf
    have r := h.head.shrink sub
    have s := h.tail.restrict sub
    by_cases g : allowed d t f
    · have le := allowed_le r.le g
      constructor
      · intro i
        have a := le i
        unfold take at a
        linarith only [a,h.over i,h.cap i]
      · intro ne
        obtain ⟨e,he,t',ready,rel⟩ := reply hz.le le (r.next f hf g) ne
        have del := (erase_subset e (V.erase f)).trans (erase_subset f V)
        refine ⟨e,he,ih (S:=S) (y:=y) (b:=b) (t:=t')
          ⟨ready,h.cash,s.restrict del,h.cap,?_⟩⟩
        intro i
        have a := rel i
        unfold take at a
        unfold shift
        linarith only [h.over i,a]
    · have paid := r.spend hz.le hf g
      cases S with
      | zero =>
        have a := h.cash
        rw [Nat.cast_zero,zero_mul] at a
        linarith only [paid.nonneg,a,credit_pos hz d]
      | succ m =>
        rw [Safe] at s
        obtain ⟨le,k'⟩ := s V (Subset.refl _) f hf
        constructor
        · intro i
          linarith only [h.over i,le i,r.le i]
        · intro ne
          obtain ⟨e,he,rest⟩ := k' ne
          refine ⟨e,he,ih (S:=m) (y:=shift y f e) (b:=b-credit z d) (t:=t)
            ⟨paid.shrink (erase_subset _ _),?_,rest,?_,?_⟩⟩
          · have a := h.cash
            rw [Nat.cast_succ,add_mul,one_mul] at a
            linarith only [a]
          · intro i
            unfold shift
            exact (sub_le_self _ (show 0 ≤ bit e i by unfold bit; split <;> norm_num)).trans (le i)
          · intro i
            unfold shift
            linarith only [h.over i]

end ExpLayer

open ExpLayer

variable {n T S D r : ℕ} {U : Edges (Fin n)} {x : Fin n → ℝ} {z d B : ℝ}

theorem exponential_reduction (hz : 0 < z) (hd : 0 ≤ d) (nn : 0 ≤ B)
    (bound : price n z ≤ (S : ℝ) * credit z d) (sub : U ⊆ boardEdges n)
    (small : Safe B S U (fun _ => 0)) (initial : ∀ i, x i ≤ 0) :
    Safe (d+B) T U x := by
  have h : ExpLayer.Frame d z (price n z) B S U x (fun _ => 0) (fun _ => 0) :=
    ⟨ExpLayer.init hz.le hd sub,bound,small,fun _ => nn,fun i => by simpa using initial i⟩
  exact h.safe hz T

/-- An exponential reduction followed by the two-register recursion. -/
theorem exponential_degree (hz : 0 < z) (hd : 0 ≤ d)
    (bound : n * exp (z + (n:ℝ)*z^2/2) ≤ (16:ℝ)^r *
      (exp (z*(d-1))*(exp (z^2/2)-1)))
    (hD : 0 < D) (pow : 128*(height n + 1) ≤ (D:ℝ)^4)
    (sub : U ⊆ boardEdges n) (initial : ∀ i, x i ≤ 0) :
    Protect (d+scale n D r) T U x := by
  have h : price n z ≤ ((16^r:ℕ) : ℝ) * credit z d := by
    unfold credit price
    push_cast
    exact bound
  exact (exponential_reduction (T:=T) hz hd (scale_nn n D r) h sub
    (scales hD pow sub (fun _ => le_rfl) r) initial).protect

end PrefixGame
