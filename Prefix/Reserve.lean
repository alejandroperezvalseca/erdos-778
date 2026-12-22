/- A recursively usable guarantee for the maximum-degree game.
   Arbitrary free edges may be dropped between consecutive rounds. -/
import Centers.Strategy
import Mathlib.Data.Finset.Prod

open Finset Erdos778 Star Degree Centers
noncomputable section
namespace PrefixGame

def Safe {n : ℕ} (limit : ℝ) :
    ℕ → Edges (Fin n) → (Fin n → ℝ) → Prop
  | 0,_,_ => True
  | T+1,U,x => ∀ V ⊆ U, ∀ f ∈ V, (∀ i, x i + bit f i ≤ limit) ∧
      ((V.erase f).Nonempty → ∃ e ∈ V.erase f,
        Safe limit T ((V.erase f).erase e) (shift x f e))

variable {n j T S : ℕ} {a b : Record n} {U V D : Edges (Fin n)} {B d L : ℝ}
    {x : Fin n → ℝ} {e f : Sym2 (Fin n)} {C C' W W' : Finset (Fin n)}

theorem Safe.restrict (h : Safe B T U x) (sub : V ⊆ U) : Safe B T V x := by
  cases T with
  | zero => trivial
  | succ k =>
    rw [Safe] at h ⊢
    intro W qw
    exact h W (qw.trans sub)

theorem Safe.protect (h : Safe B T U x) : Protect B T U x := by
  induction T generalizing U x with
  | zero => trivial
  | succ k ih =>
    rw [Safe] at h
    rw [Protect]
    intro f hf
    obtain ⟨le,k⟩ := h U (Subset.refl _) f hf
    refine ⟨le,fun hn => ?_⟩
    obtain ⟨e,he,r⟩ := k hn
    exact ⟨e,he,ih r⟩

/-- All forwarded P moves have one end in each of two growing sets. -/
def pool (C W : Finset (Fin n)) : Edges (Fin n) :=
  (C ×ˢ W).image fun p => s(p.1,p.2)

theorem pool_mono (hc : C ⊆ C') (hw : W ⊆ W') : pool C W ⊆ pool C' W' :=
  image_subset_image (product_subset_product hc hw)

theorem pool_size (sub : D ⊆ pool C W) : D.card ≤ C.card * W.card := by
  apply (card_le_card sub).trans
  unfold pool
  exact card_image_le.trans (card_product C W).le

def clear (C : Finset (Fin n)) (f : Sym2 (Fin n)) : Prop :=
  ∀ x ∈ f, x ∉ C

theorem clear_reg (hb : f ∈ boardEdges n) (p : clear C f) : reg C f := by
  rw [← board_univ] at hb
  obtain ⟨i,_,j,_,_,rfl⟩ := Star.endpoints hb
  exact ⟨i,by simp,p i (by simp)⟩

theorem in_pool (hb : f ∈ boardEdges n) (p : ¬clear C f) (q : ¬reg W f) :
    f ∈ pool C W := by
  rw [← board_univ] at hb
  obtain ⟨i,_,j,_,_,rfl⟩ := Star.endpoints hb
  have hw (v) (hv : v ∈ s(i,j)) : v ∈ W := by
    by_contra hn
    exact q ⟨v,hv,hn⟩
  by_cases hi : i ∈ C
  · exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hw j (by simp)⟩,rfl⟩
  have hj : j ∈ C := by
    by_contra hn
    apply p
    intro y hy
    rcases Sym2.mem_iff.mp hy with rfl|rfl <;> assumption
  exact mem_image.mpr ⟨(j,i),mem_product.mpr ⟨hj,hw i (by simp)⟩,Sym2.eq_swap⟩

theorem reserve (hd : 0 < d) (hL : 1 ≤ L)
    (bound : 8*(L+1)*(T:ℝ)^2 ≤ (S:ℝ)*d^4) (jt : j ≤ T)
    (ha : Record.Stable d 1 j U a) (hb : Record.Stable d L j U b)
    (sub : D ⊆ pool (Record.active d a) (Record.active d b)) :
    D.card ≤ S := by
  have h₁ := ha.count hd le_rfl
  have h₂ := hb.count hd hL
  have nn : 0 ≤ L+1 := by linarith
  have h₃ : (D.card:ℝ) ≤ ((Record.active d a).card:ℝ) * (Record.active d b).card :=
    by exact_mod_cast pool_size sub
  have h₄ : (j:ℝ)^2 ≤ (T:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr jt) _
  suffices (D.card:ℝ) ≤ S by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d^4 by positivity)
  calc
    _ ≤ ((Record.active d a).card:ℝ) * (Record.active d b).card * d^4 :=
      mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = (((Record.active d a).card:ℝ) * d^2) *
        (((Record.active d b).card:ℝ) * d^2) := by ring
    _ ≤ 2*((1:ℝ)+1)*j * (2*(L+1)*j) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = 8*(L+1)*(j:ℝ)^2 := by ring
    _ ≤ 8*(L+1)*(T:ℝ)^2 := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ ≤ _ := bound

end PrefixGame
