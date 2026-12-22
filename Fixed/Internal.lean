/- Each ordered pair of distinct rows occurs only once as an edge. -/
import Fixed.Count

open Finset
namespace Fixed.Table

variable {n p : ℕ} {T : Table n p} {i : V n}

def internal (Q e : Sub n) : ℕ := ∑ x ∈ Q, ∑ y ∈ Q.erase x, both e x y

theorem internal_formula (Q e : Sub n) :
    internal Q e = (Q ∩ e).card * ((Q ∩ e).card - 1) := by
  let c := (Q ∩ e).card - 1
  have eq : ∀ x ∈ Q, ∑ y ∈ Q.erase x, both e x y = if x ∈ e then c else 0 := by
    intro x hx
    by_cases h : x ∈ e
    · simp only [both,h,true_and,sum_boole,Nat.cast_id,↓reduceIte]
      have he : ((Q.erase x).filter (· ∈ e)) = (Q ∩ e).erase x := by ext; simp [and_assoc]
      rw [he,card_erase_of_mem (mem_inter.mpr ⟨hx,h⟩)]
    · simp [both,h]
  unfold internal
  rw [sum_congr rfl eq,←sum_filter,sum_const_nat (m:=c) (by intros; rfl)]
  rfl

theorem internal_bound (Q e : Sub n) : 2 * (Q ∩ e).card ≤ 2 + internal Q e := by
  rw [internal_formula]
  generalize (Q ∩ e).card = a
  cases a with
  | zero => decide
  | succ a =>
    rw [Nat.succ_sub_one]
    cases a with
    | zero => decide
    | succ b => nlinarith

theorem internal_total (T : Table n p) (Q : Sub n) :
    ∑ k, (internal Q (T.l k) + internal Q (T.r k)) = Q.card * (Q.card - 1) := by
  unfold internal
  simp_rw [←sum_add_distrib]
  rw [sum_comm]
  apply sum_const_nat
  intro x hx
  rw [sum_comm]
  rw [sum_const_nat (m:=1) (fun y hy => T.covers x y (mem_erase.mp hy).1.symm)]
  simp [card_erase_of_mem hx]

namespace Obstruction
variable (o : T.Obstruction i)

theorem internal_point (k : Fin p) :
    2 * o.mass k ≤ 2 * hit (T.support k) i + 4 * hit o.U k +
      (internal o.Q (T.l k) + internal o.Q (T.r k)) := by
  have hl := internal_bound o.Q (T.l k)
  have hr := internal_bound o.Q (T.r k)
  by_cases a : k ∈ T.mask i
  · have opp := o.opposite a
    have na := disjoint_left.mp o.free.symm a
    simp only [hit,mem_mask.mp a,na,↓reduceIte]
    cases e : T.fav i k <;> simp only [e,Bool.not_false,Bool.not_true,plus,
      Bool.false_eq_true,↓reduceIte] at opp
    · have h : o.mass k ≤ (o.Q ∩ T.l k).card :=
        card_le_card (fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (opp hx)).1⟩)
      omega
    · have h : o.mass k ≤ (o.Q ∩ T.r k).card :=
        card_le_card (fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (opp hx)).1⟩)
      omega
  · by_cases b : k ∈ o.U
    · have h : o.mass k ≤ (o.Q ∩ T.l k).card + (o.Q ∩ T.r k).card := by
        apply le_trans _ (card_union_le _ _)
        apply card_le_card
        simp only [support,plus,Bool.false_eq_true,↓reduceIte]
        intro x hx
        simp only [mem_inter,mem_union,mem_sdiff] at hx ⊢
        grind
      simp only [hit,b,↓reduceIte]
      omega
    · simp [o.absent a b]

theorem internal_ineq :
    2*(o.Q.card*T.d i) ≤ 2*T.d i + 4*(o.Q.card-1) + o.Q.card*(o.Q.card-1) := by
  have h := sum_le_sum (s:=univ) (fun k _ => o.internal_point k)
  rw [←mul_sum,o.mass_total,sum_add_distrib,internal_total,sum_add_distrib,←mul_sum,
      ←mul_sum,T.d_sum,hit_sum] at h
  have := o.lt
  omega

theorem large : 2*T.d i ≤ o.Q.card + 4 := by
  have h := o.internal_ineq
  have hq := o.two
  generalize o.Q.card = q at *
  have he : q-1+1 = q := by omega
  by_contra! hsmall
  nlinarith [Nat.mul_lt_mul_of_pos_right hsmall (show 0 < q - 1 by omega),
    congrArg (fun x => x * T.d i) he]

end Obstruction
end Fixed.Table
