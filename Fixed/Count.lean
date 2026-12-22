/- Three bounds from the exceptional columns, and the exclusion of their other endpoints. -/
import Fixed.Hall

open Finset
namespace Fixed.Table
variable {n p : ℕ} {T : Table n p} {i : V n}

theorem plus_edge {k : Fin p} {b : Bool} {x y : V n}
    (hx : x ∈ T.plus k b) (hy : y ∈ T.plus k b) :
    1 ≤ both (T.l k) x y + both (T.r k) x y := by
  cases b <;> simp [plus] at hx hy
  · simp [both,hx.1,hy.1,hx.2]
  · simp [both,hx.1,hy.1,hx.2]

namespace Obstruction
variable (o : T.Obstruction i)

theorem avoids : i ∉ o.Q := fun h => (T.mem_Cand.mp (o.candidates h)).1 rfl
theorem sizes {j : V n} (hj : j ∈ o.Q) : T.d j = T.d i :=
  (T.mem_Cand.mp (o.candidates hj)).2.1
theorem banned {j : V n} {k : Fin p} (hj : j ∈ o.Q) (hk : k ∈ T.mask i) :
    j ∉ T.plus k (T.fav i k) := (T.mem_Cand.mp (o.candidates hj)).2.2 k hk

theorem excluded_col (k : Fin p) : T.special i k ≤
    ∑ j ∈ (univ.erase i \ o.Q), (both (T.l k) i j + both (T.r k) i j) := by
  by_cases a : k ∈ T.mask i
  · by_cases s : T.special i k = 0
    · exact s ▸ Nat.zero_le _
    have ha := T.fav_active a
    have pos := card_pos.mpr ⟨i,ha⟩
    have pair : (T.plus k (T.fav i k)).card = 2 ∧ T.special i k = 1 := by
      simp only [special,hit,mem_mask.mp a,↓reduceIte,one_mul] at s ⊢
      cases eq : T.fav i k <;> rw [eq] at pos <;>
        rcases T.kind k with h|h|h <;> omega
    obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp pair.1
    rw [pair.2]
    obtain ⟨j,hj,hji⟩ : ∃ j ∈ T.plus k (T.fav i k), j ≠ i := by
      rw [hxy] at ha ⊢
      rcases mem_insert.mp ha with h|h
      · exact ⟨y,by simp,by rw [h]; exact hne.symm⟩
      · exact ⟨x,by simp,by rw [mem_singleton.mp h]; exact hne⟩
    have extj : j ∈ (univ.erase i \ o.Q) := mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨hji,mem_univ _⟩,fun h => o.banned h a hj⟩
    exact (plus_edge ha hj).trans (single_le_sum
      (f:=fun j => both (T.l k) i j + both (T.r k) i j) (fun _ _ => Nat.zero_le _) extj)
  · have na : i ∉ T.support k := fun h => a (mem_mask.mpr h)
    simp [special,hit,na]

theorem excluded : o.Q.card + T.K i + 1 ≤ n := by
  have sub : o.Q ⊆ univ.erase i := fun j hj => mem_erase.mpr
    ⟨(T.mem_Cand.mp (o.candidates hj)).1,mem_univ _⟩
  have qbound := card_le_card sub
  have h : T.K i ≤ (univ.erase i \ o.Q).card * 1 := by
    unfold K
    apply (sum_le_sum (fun k _ => o.excluded_col k)).trans
    rw [sum_comm]
    exact le_of_eq (sum_const_nat (fun j hj =>
      T.covers i j (mem_erase.mp (mem_sdiff.mp hj).1).1.symm))
  rw [card_sdiff_of_subset sub] at h
  simp at h qbound
  have := i.isLt
  omega

def mass (k : Fin p) := (o.Q ∩ T.support k).card

theorem mass_total : ∑ k, o.mass k = o.Q.card * T.d i := by
  have eq : ∀ k, o.mass k = ∑ j ∈ o.Q, hit (T.support k) j := fun k => by
    simp only [hit,sum_boole,Nat.cast_id,mass]
    congr 1
  simp_rw [eq]
  rw [sum_comm]
  simp_rw [d_sum]
  exact sum_const_nat (fun _ hj => o.sizes hj)

theorem opposite {k : Fin p} (a : k ∈ T.mask i) :
    o.Q ∩ T.support k ⊆ T.plus k (!T.fav i k) := by
  intro j hj
  obtain ⟨hq,hs⟩ := mem_inter.mp hj
  rw [←T.sides k (T.fav i k)] at hs
  exact (mem_union.mp hs).resolve_left (o.banned hq a)

theorem absent {k : Fin p} (a : k ∉ T.mask i) (b : k ∉ o.U) : o.mass k = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨hq,hs⟩ := mem_inter.mp hj
  exact b ((mem_union.mp (o.union j hq (mem_mask.mpr hs))).resolve_left a)

theorem point (k : Fin p) :
    o.mass k ≤ hit (T.support k) i + T.special i k + 4*hit o.U k ∧
    o.mass k + 2*(hit (T.support k) i * T.blank k) ≤
      hit (T.support k) i + T.special i k + o.Q.card * hit o.U k ∧
    o.mass k + T.special i k ≤ hit (T.support k) i + 2*T.big k + 2*hit o.U k := by
  by_cases a : k ∈ T.mask i
  · have na := disjoint_left.mp o.free.symm a
    have hm : o.mass k ≤ (T.plus k (!T.fav i k)).card := card_le_card (o.opposite a)
    have pos := card_pos.mpr ⟨i,T.fav_active a⟩
    simp only [special,hit,mem_mask.mp a,na,↓reduceIte,one_mul,mul_zero,add_zero]
    cases eq : T.fav i k <;> simp only [eq,Bool.not_false,Bool.not_true] at hm pos <;>
      rcases T.kind k with h|h|h <;> omega
  · have na : i ∉ T.support k := fun h => a (mem_mask.mpr h)
    by_cases b : k ∈ o.U
    · have hq : o.mass k ≤ o.Q.card := card_le_card inter_subset_left
      have hs : o.mass k ≤ (T.support k).card := card_le_card inter_subset_right
      simp only [special,hit,na,b,↓reduceIte,zero_mul,mul_one,zero_add]
      rcases T.kind k with h|h|h <;> omega
    · simp [o.absent a b,special,hit,na]

theorem coarse : o.Q.card * T.d i ≤ T.d i + T.K i + 4*(o.Q.card-1) := by
  have h := sum_le_sum (s:=univ) (fun k _ => (o.point k).1)
  rw [o.mass_total,sum_add_distrib,sum_add_distrib,T.d_sum,←mul_sum,hit_sum] at h
  have := o.lt
  unfold K
  omega

theorem single : o.Q.card * T.d i + 2*T.J i ≤
    T.d i + T.K i + o.Q.card*(o.Q.card-1) := by
  have h := sum_le_sum (s:=univ) (fun k _ => (o.point k).2.1)
  simp only [sum_add_distrib,o.mass_total,←mul_sum,T.d_sum,hit_sum] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt o.lt)) _)

theorem tight : o.Q.card * T.d i + T.K i ≤ T.d i + 2*T.D + 2*(o.Q.card-1) := by
  have h := sum_le_sum (s:=univ) (fun k _ => (o.point k).2.2)
  simp only [sum_add_distrib,o.mass_total,←mul_sum,T.d_sum,hit_sum] at h
  have := o.lt
  unfold K D
  omega

end Obstruction
end Fixed.Table
