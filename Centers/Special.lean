/- Active-active attacks are paid for by a separate exponential
   potential. Its reply is free to use an edge of either kind. -/
import Centers.Edges

open Finset Erdos778 Star Degree
noncomputable section
namespace Centers

structure Special (n : ℕ) where
  attacks : Edges (Fin n)
  replies : Fin n → ℕ

namespace Special
variable {n : ℕ} {Z Z' : Finset (Fin n)} {U V : Edges (Fin n)}
    {η : ℝ} {a : Special n} {e f : Sym2 (Fin n)}

def empty (n : ℕ) : Special n := ⟨∅,fun _ => 0⟩

def net (a : Special n) (i : Fin n) : ℝ := (score a.attacks i : ℝ) - a.replies i

def wt (η : ℝ) (Z : Finset (Fin n)) (a : Special n) (i : Fin n) :=
  if i ∈ Z then (1+η)^(score a.attacks i) * (1-η)^(a.replies i) else 0

def attack (a : Special n) (e : Sym2 (Fin n)) : Special n :=
  ⟨insert e a.attacks,a.replies⟩

def reply (Z : Finset (Fin n)) (a : Special n) (e : Sym2 (Fin n)) : Special n :=
  ⟨a.attacks,fun i => if i ∈ Z ∧ i ∈ e then a.replies i + 1 else a.replies i⟩

def value (w : Fin n → ℝ) := ∑ i, w i

structure Paid (η : ℝ) (Z : Finset (Fin n)) (U : Edges (Fin n)) (a : Special n) : Prop where
  sub : a.attacks ⊆ board Z
  past : Disjoint a.attacks U
  zero : ∀ i ∉ Z, a.replies i = 0
  cap : value (wt η Z a) ≤ (1+η)*Z.card

structure Ready (η : ℝ) (Z : Finset (Fin n)) (U : Edges (Fin n)) (a : Special n)
    : Prop extends Paid η Z U a where
  reserve : ∀ e ∈ U, value (wt η Z a) + η*cost (wt η Z a) e ≤ (1+η)*Z.card

theorem init (η : ℝ) (U : Edges (Fin n)) : Ready η ∅ U (empty n) := by
  constructor
  · constructor <;> simp [empty,value,wt]
  · simp [value,cost,wt]

theorem wt_nn (hη : 0 < η) (h1 : η < 1) (Z : Finset (Fin n)) (a : Special n)
    (i : Fin n) : 0 ≤ wt η Z a i := by
  have hh : 0 < 1-η := by linarith
  unfold wt
  split <;> positivity

theorem count (sub : a.attacks ⊆ board Z) (i : Fin n) :
    score a.attacks i ≤ Z.card := by
  let T := Z.image (fun j => s(i,j))
  have hs : a.attacks.filter (i ∈ ·) ⊆ T := by
    intro g hg
    obtain ⟨hg,hi⟩ := mem_filter.mp hg
    obtain ⟨x,hx,y,hy,_,rfl⟩ := Star.endpoints (sub hg)
    rcases Sym2.mem_iff.mp hi with rfl|rfl
    · exact mem_image.mpr ⟨y,hy,rfl⟩
    · exact mem_image.mpr ⟨x,hx,Sym2.eq_swap⟩
  exact (card_le_card hs).trans card_image_le

theorem mass_mono {u v : Fin n → ℝ} (h : ∀ i, u i ≤ v i) (e : Sym2 (Fin n)) :
    cost u e ≤ cost v e := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (h i) (by unfold bit; split <;> norm_num)

theorem Ready.shrink (h : Ready η Z U a) (sub : V ⊆ U) : Ready η Z V a :=
  ⟨⟨h.sub,h.past.mono_right sub,h.zero,h.cap⟩,fun _ he => h.reserve _ (sub he)⟩

theorem Ready.expand (h : Ready η Z U a) (hη : 0 < η) (hz : Z ⊆ Z') :
    Ready η Z' U a := by
  let c := fun i : Fin n => if i ∈ Z'\Z then (1:ℝ) else 0
  have eq (i : Fin n) : wt η Z' a i = wt η Z a i + c i := by
    by_cases hi : i ∈ Z
    · simp [wt,c,hi,hz hi]
    · simp [wt,c,hi,h.zero _ hi,score_out h.sub hi]
  have amt : ∑ i, c i = ((Z'\Z).card : ℝ) := by
    simp [c]
    congr 1
    ext i
    simp
  have balance : (Z.card : ℝ)+ (Z'\Z).card = Z'.card := by
    exact_mod_cast (show Z.card+(Z'\Z).card = Z'.card by
      rw [card_sdiff_of_subset hz,Nat.add_sub_of_le (card_le_card hz)])
  have tot : value (wt η Z' a) = value (wt η Z a) + (Z'\Z).card := by
    simp only [value,eq,sum_add_distrib,amt]
  constructor
  · constructor
    · intro e he
      obtain ⟨i,hi,j,hj,ne,rfl⟩ := Star.endpoints (h.sub he)
      exact mem_board.mpr ⟨hz hi,hz hj,ne⟩
    · exact h.past
    · exact fun i hi => h.zero i (fun g => hi (hz g))
    · rw [tot,← balance]
      nlinarith [h.cap,Nat.cast_nonneg (α:=ℝ) (Z'\Z).card]
  · intro e he
    have le : cost (wt η Z' a) e ≤ cost (wt η Z a) e + (Z'\Z).card := by
      rw [← amt,cost,cost,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [eq,add_mul]
      apply add_le_add le_rfl
      by_cases hi : i ∈ e <;> simp [bit,hi,c]
      split <;> norm_num
    rw [tot,← balance]
    linarith only [h.reserve e he,mul_le_mul_of_nonneg_left le hη.le]

theorem hit_eq (fresh : e ∉ a.attacks) (i : Fin n) :
    score (insert e a.attacks) i = score a.attacks i + if i ∈ e then 1 else 0 := by
  by_cases hi : i ∈ e <;> simp [score,filter_insert,fresh,hi]

theorem attack_net (fresh : e ∉ a.attacks) (i : Fin n) :
    net (attack a e) i = net a i + bit e i := by
  simp only [net,attack,hit_eq fresh]
  by_cases hi : i ∈ e <;> simp [bit,hi]
  ring

theorem reply_net (Z : Finset (Fin n)) (a : Special n) (e : Sym2 (Fin n)) (i : Fin n) :
    net a i - bit e i ≤ net (reply Z a e) i := by
  by_cases hz : i ∈ Z <;> by_cases he : i ∈ e <;>
    simp [net,reply,bit,hz,he]
  linarith

theorem Ready.take (h : Ready η Z U a) (he : e ∈ U) (spec : e ∈ board Z) :
    Paid η Z (U.erase e) (attack a e) := by
  have fresh : e ∉ a.attacks := disjoint_right.mp h.past he
  constructor
  · exact insert_subset spec h.sub
  · exact disjoint_left.mpr fun g hg hu => by
      rcases mem_insert.mp hg with rfl|hg'
      · exact notMem_erase _ _ hu
      · exact disjoint_left.mp h.past hg' (mem_erase.mp hu).2
  · exact h.zero
  · have eq (i : Fin n) : wt η Z (attack a e) i =
        wt η Z a i + η * (wt η Z a i * bit e i) := by
      by_cases hz : i ∈ Z <;> by_cases hi : i ∈ e <;>
        simp [wt,attack,hz,hit_eq fresh,hi,pow_succ,bit]
      ring
    simp only [value,eq,sum_add_distrib,← mul_sum]
    exact h.reserve e he

theorem Paid.respond (h : Paid η Z U a) (hη : 0 < η) (h1 : η < 1)
    (best : ∀ f ∈ U, cost (wt η Z a) f ≤ cost (wt η Z a) e) :
    Ready η Z (U.erase e) (reply Z a e) := by
  have eq (i : Fin n) : wt η Z (reply Z a e) i =
      wt η Z a i - η * (wt η Z a i * bit e i) := by
    by_cases hz : i ∈ Z <;> by_cases hi : i ∈ e <;>
      simp [wt,reply,hz,hi,pow_succ,bit]
    ring
  have point (i : Fin n) : wt η Z (reply Z a e) i ≤ wt η Z a i := by
    rw [eq]
    have hn := wt_nn hη h1 Z a i
    have hp : 0 ≤ bit e i := by unfold bit; split <;> norm_num
    exact sub_le_self _ (by positivity)
  have pay : value (wt η Z (reply Z a e)) = value (wt η Z a) - η*cost (wt η Z a) e := by
    simp only [value,eq,sum_sub_distrib,← mul_sum,cost]
  constructor
  · constructor
    · exact h.sub
    · exact h.past.mono_right (erase_subset _ _)
    · intro i hi
      simp [reply,hi,h.zero i hi]
    · exact le_trans (sum_le_sum (fun i _ => point i)) h.cap
  · intro f hf
    have le := (mass_mono point f).trans (best f (mem_erase.mp hf).2)
    rw [pay]
    linarith only [h.cap,mul_le_mul_of_nonneg_left le hη.le]

end Special
end Centers
