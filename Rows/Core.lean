/-
On the internal complete graph the starter can require a nonzero outcome
as well as weak comparison of the two extremes and their multiplicities.
-/
import Rows.Exchange
import Rows.Bias

open Finset Erdos778 Star
open scoped Classical
namespace Rows
variable {n : ℕ} {R B : Edges (Fin n)}

/-- The score on a completed board, red degree minus blue degree. -/
def bias (R : Edges (Fin n)) (x : Fin n) : ℤ := 2 * (score R x : ℤ) - n + 1

theorem flip (he : R ∪ B = boardEdges n) (hd : Disjoint R B) :
    bias R = -bias B := by
  ext x
  have := score_partition he hd x
  simp only [bias,Pi.neg_apply]
  omega

theorem total (hs : R ⊆ boardEdges n) :
    ∑ x, bias R x = 4 * (R.card : ℤ) - (n : ℤ) * n + n := by
  unfold bias
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,←Nat.cast_sum,sum_score hs]
  push_cast
  omega

theorem flat_sizes (he : R ∪ B = boardEdges n) (hd : Disjoint R B)
    (hz : ∀ x, (-bias R) x = 0) : R.card = B.card := by
  have hr : R ⊆ boardEdges n := he ▸ subset_union_left
  have hb : B ⊆ boardEdges n := he ▸ subset_union_right
  have eq : ∑ x, score R x = ∑ x, score B x := by
    apply sum_congr rfl
    intro x _
    have h := hz x
    simp only [Pi.neg_apply,bias] at h
    have := score_partition he hd x
    omega
  rw [sum_score hr,sum_score hb] at eq
  omega

/-- A nonzero vector with zero sum and entries in {-2,0,2} has the two
extreme counts equal. -/
theorem equal_tails {p : Fin n → ℤ}
    (small : ∀ x, p x = -2 ∨ p x = 0 ∨ p x = 2)
    (hz : ∑ x, p x = 0) (nz : ¬∀ x, p x = 0) : ¬Target p := by
  rintro (ha | h)
  · obtain ⟨b,hb,hl,hc⟩ := ha
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
    have hxb := (mem_filter.mp hx).2
    have hb' : b ≤ 2 := by rcases small x with h|h|h <;> omega
    have dec : ∀ i, p i =
        2 * (if b ≤ p i then 1 else 0) - 2 * (if p i ≤ -b then 1 else 0) := by
      intro i
      have := small i
      split <;> split <;> omega
    have eq := sum_congr (s₁:=univ) rfl (fun i _ => dec i)
    rw [hz,sum_sub_distrib,←mul_sum,←mul_sum,sum_boole,sum_boole] at eq
    omega
  · exact nz h

private theorem score_transfer {e : Sym2 (Fin n)} (he : e ∉ R) (x : Fin n) :
    score (insert e R) x = score R x + if x ∈ e then 1 else 0 := by
  by_cases hx : x ∈ e
  · have hn : e ∉ R.filter (x ∈ ·) := fun h => he (mem_filter.mp h).1
    simp [score,hx,filter_insert,card_insert_of_notMem hn]
  · simp [score,filter_insert,hx]

theorem exchange (hr : R ⊆ boardEdges n) (hz : ∀ x, (-bias R) x = 0)
    {e f : Sym2 (Fin n)} (he : e ∈ R) (hf : f ∉ R) (hf' : f ∈ boardEdges n) :
    ¬Target (-bias (insert f (R.erase e))) := by
  let T := R.erase e
  let S := insert f T
  have hs : S ⊆ boardEdges n := insert_subset_iff.mpr ⟨hf',(erase_subset _ _).trans hr⟩
  have hn : f ∉ T := fun h => hf ((erase_subset _ _) h)
  have he' : e ∉ T := notMem_erase _ _
  have hcard : S.card = R.card := by
    change (insert f T).card = _
    rw [card_insert_of_notMem hn]
    exact card_erase_add_one he
  have rel (x : Fin n) : (-bias S) x =
      2 * (if x ∈ e then 1 else 0) - 2 * (if x ∈ f then 1 else 0) := by
    have hc := hz x
    conv at hc => lhs; rw [←insert_erase he]
    change (-bias (insert e T)) x = 0 at hc
    change (-bias (insert f T)) x = _
    simp only [Pi.neg_apply,bias,score_transfer hn,score_transfer he'] at *
    split <;> split <;> split_ifs at * <;> omega
  apply equal_tails
  · intro x
    rw [rel]
    split <;> split <;> omega
  · change ∑ x, (-bias S) x = 0
    simp only [Pi.neg_apply,sum_neg_distrib,total hs,hcard,←total hr]
    rw [←sum_neg_distrib]
    exact sum_eq_zero fun x _ => hz x
  · intro h
    apply hf
    have eq : f = e := by
      apply Sym2.ext
      intro x
      have h' := rel x
      rw [h x] at h'
      split at h' <;> split at h' <;> first | omega | tauto
    exact eq.symm ▸ he

/-- The nonzero comparison used when the two outer vertices are removed.
The defender (blue here) has the first move on the internal board. -/
theorem start_good (hn : 2 ≤ n) :
    Play false (boardEdges n) false (fun R => Good (bias R)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  suffices hh : Play false (boardEdges n) false (fun R => ¬ Target (bias R)) from
    hh.weaken fun _ _ h => good_of_not h
  by_contra h
  let P (A : Edges (Fin n)) := Target (-bias A)
  have second : Play false (boardEdges n) true P := by
    apply Play.counter (t:=false) h
    intro A B he hd hg
    unfold P
    rw [←flip he hd]
    exact not_not.mp hg
  have first : Play false (boardEdges n) false P := by
    apply (Play.skip rfl second.allow).normalize _ (Subset.refl _)
    intro A B hs hp
    apply target_up hp
    intro x
    have := score_mono hs x
    simp only [Pi.neg_apply,bias]
    omega
  have ne : (boardEdges n).Nonempty := card_pos.mp (by
    rw [card_boardEdges]
    exact Nat.choose_pos hn)
  obtain ⟨A,B,he,hd,ha,hb,hend⟩ := Play.duel_exchange ne second first
  have hz : ∀ x, (-bias A) x = 0 := by
    apply opposed ha
    rw [neg_neg,flip he hd]
    exact hb
  rcases hend with hsize | ⟨e,he',f,hf,hs⟩
  · have := flat_sizes he hd hz
    omega
  · exact exchange (he ▸ subset_union_left) hz he' (disjoint_right.mp hd hf)
      (he ▸ mem_union_right A hf) hs

end Rows
