/- Counting uncancelled incidences. -/
import Fixed.Table

open Finset
namespace Fixed.Table
variable {n p : ℕ} (T : Table n p)

def blank (k : Fin p) : ℕ := if T.r k = ∅ then 1 else 0
def big (k : Fin p) : ℕ := if (T.support k).card = 4 then 1 else 0
def H := ∑ k, T.blank k
def D := ∑ k, T.big k
def special (i : V n) (k : Fin p) := hit (T.support k) i * (T.big k + T.blank k)
def K (i : V n) := ∑ k, T.special i k
def J (i : V n) := ∑ k, hit (T.support k) i * T.blank k

theorem col_bound (k : Fin p) (x y : V n) (h : x ≠ y) :
    both (T.l k) x y + both (T.r k) x y ≤ 1 :=
  (single_le_sum (f:=fun a => both (T.l a) x y + both (T.r a) x y)
    (fun _ _ => Nat.zero_le _) (mem_univ k)).trans_eq (T.covers x y h)

theorem overlap (k : Fin p) : (T.l k ∩ T.r k).card ≤ 1 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
  have hh := T.col_bound k x y ne
  simp [both,(mem_inter.mp hx).1,(mem_inter.mp hx).2,
    (mem_inter.mp hy).1,(mem_inter.mp hy).2] at hh

theorem kind (k : Fin p) :
    ((T.plus k true).card = 1 ∧ (T.plus k false).card = 1 ∧
      T.big k = 0 ∧ T.blank k = 0 ∧ (T.support k).card = 2) ∨
    ((T.plus k true).card = 2 ∧ (T.plus k false).card = 2 ∧
      T.big k = 1 ∧ T.blank k = 0 ∧ (T.support k).card = 4) ∨
    ((T.plus k true).card = 2 ∧ (T.plus k false).card = 0 ∧
      T.big k = 0 ∧ T.blank k = 1 ∧ (T.support k).card = 2) := by
  have h := T.overlap k
  have hl := card_sdiff_add_card_inter (T.l k) (T.r k)
  have hr := card_sdiff_add_card_inter (T.r k) (T.l k)
  rw [inter_comm] at hr
  have hsum : (T.support k).card = (T.plus k true).card + (T.plus k false).card :=
    card_union_of_disjoint (T.separated k true)
  have h₁ := T.sizeL k
  have h₂ := T.sizeR k
  simp only [plus,↓reduceIte,Bool.false_eq_true] at hsum ⊢
  unfold big blank
  simp only [←card_eq_zero]
  split_ifs <;> omega

theorem total_d : ∑ i, T.d i = 2*p + 2*T.D := by
  simp_rw [← T.d_sum]
  rw [sum_comm]
  simp_rw [hit_sum]
  have h : ∀ k, (T.support k).card = 2 + 2*T.big k := fun k => by
    rcases T.kind k with a|a|a <;> omega
  simp_rw [h]
  rw [sum_add_distrib,←mul_sum]
  simp [D,mul_comm]

theorem total_special : ∑ i, T.K i = 4*T.D + 2*T.H := by
  unfold K special H D
  rw [sum_comm,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [←sum_mul,hit_sum]
  rcases T.kind k with ⟨_,_,a,b,c⟩|⟨_,_,a,b,c⟩|⟨_,_,a,b,c⟩ <;> simp [a,b,c]

theorem total_blank : ∑ i, T.J i = 2*T.H := by
  unfold J H
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [←sum_mul,hit_sum]
  rcases T.kind k with ⟨_,_,_,b,c⟩|⟨_,_,_,b,c⟩|⟨_,_,_,b,c⟩ <;> simp [b,c]

theorem blank_le : T.H ≤ 1 := T.blanks

theorem edge_count : n*(n-1)+2*T.H = 4*p := by
  have h : ∑ i, ∑ k, (hit (T.l k) i + hit (T.r k) i) = n*(n-1) := by
    rw [sum_const_nat (m:=n-1) (fun i _ => by have := T.count_inc i; omega)]
    simp
  rw [←h,sum_comm]
  unfold H
  rw [mul_sum,←sum_add_distrib]
  have h4 : ∀ k, (∑ i, (hit (T.l k) i + hit (T.r k) i)) + 2*T.blank k = 4 := fun k => by
    rw [sum_add_distrib, hit_sum, hit_sum, T.sizeL]
    rcases T.sizeR k with r|r <;> simp [blank,←card_eq_zero,r]
  simp [h4,mul_comm]

theorem special_le (i : V n) : T.K i ≤ T.d i := by
  unfold K
  rw [← T.d_sum]
  apply sum_le_sum
  intro k _
  unfold special
  rcases T.kind k with ⟨_,_,a,b,_⟩|⟨_,_,a,b,_⟩|⟨_,_,a,b,_⟩ <;> simp [a,b]

end Fixed.Table
