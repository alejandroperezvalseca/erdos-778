/- Only n = 5 survives the small cases. -/
import Fixed.Maximum

open Finset
namespace Fixed.Table

variable {p : ℕ}

theorem three {T : Table 3 p} {i : V 3} (w : T.Wins)
    (mx : ∀ j, T.d j ≤ T.d i) (h : T.d i = 2) : False := by
  obtain ⟨o⟩ := T.obstruction w (by omega) mx
  have hd : T.D = 0 := by
    apply sum_eq_zero
    intro k _
    have hb : (T.support k).card ≤ 3 := by simpa using card_le_univ (T.support k)
    simp [big,show (T.support k).card ≠ 4 by omega]
  have hq := o.two
  have lo := o.lower
  rw [h] at lo
  have := T.edge_count
  have := T.blank_le
  omega

theorem four {T : Table 4 p} {i : V 4} (w : T.Wins)
    (mx : ∀ j, T.d j ≤ T.d i) (h : T.d i = 3) : False := by
  obtain ⟨o⟩ := T.obstruction w (by omega) mx
  have hq := o.two
  have lo := o.lower
  rw [h] at lo
  have he := T.edge_count
  have hb := T.blank_le
  have small : ∀ j, T.K j ≤ 1 := by
    intro j
    have := mx j
    obtain ⟨a,ha⟩ := T.parity j
    have := T.special_le j
    by_cases hj : T.d j = 3
    · obtain ⟨o'⟩ := T.obstruction w (i:=j) (by omega) (by intro x; have := mx x; omega)
      have := o'.two
      have := o'.excluded
      omega
    · omega
  have hh := sum_le_sum (s:=univ) (fun j _ => small j)
  rw [T.total_special] at hh
  simp at hh
  omega

theorem six {T : Table 6 p} {i : V 6} (w : T.Wins)
    (mx : ∀ j, T.d j ≤ T.d i) (h : T.d i = 3) : False := by
  obtain ⟨o⟩ := T.obstruction w (by omega) mx
  have he := T.edge_count
  have hb := T.blank_le
  have := upper mx
  have hq := o.two
  have tl := o.tight
  rw [h] at tl
  have eq := uniform mx (by omega)
  obtain ⟨j,hj⟩ := some_positive (f:=T.J) (by rw [T.total_blank]; omega)
  have ej : T.d j = 3 := (eq j).trans h
  obtain ⟨v⟩ := T.obstruction w (i:=j) (by omega) (fun x => (mx x).trans_eq (eq j).symm)
  have := T.J_le j
  have := v.two
  have vt := v.tight
  rw [ej] at vt
  have vq : v.Q.card = 2 := by omega
  have vs := v.single
  rw [vq,ej] at vs
  omega

theorem seven {T : Table 7 p} {i : V 7} (w : T.Wins)
    (mx : ∀ j, T.d j ≤ T.d i) (h : T.d i = 4) : False := by
  obtain ⟨o⟩ := T.obstruction w (by omega) mx
  have he := T.edge_count
  have hb := T.blank_le
  have := upper mx
  have hq := o.large
  have tl := o.tight
  rw [h] at tl
  have eq := uniform mx (by omega)
  obtain ⟨j,hj⟩ := some_positive (f:=T.K) (by rw [T.total_special]; omega)
  have ej : T.d j = 4 := (eq j).trans h
  obtain ⟨v⟩ := T.obstruction w (i:=j) (by omega) (fun x => (mx x).trans_eq (eq j).symm)
  have := v.large
  have vt := v.tight
  rw [ej] at vt
  omega

theorem nine {T : Table 9 p} {i : V 9} (w : T.Wins)
    (mx : ∀ j, T.d j ≤ T.d i) (h : T.d i = 4) : False := by
  obtain ⟨o⟩ := T.obstruction w (by omega) mx
  have he := T.edge_count
  have := upper mx
  have hq := o.two
  have tl := o.tight
  rw [h] at tl
  omega

theorem only_five {n : ℕ} (hn : 2 ≤ n) {T : Table n p} (w : T.Wins) : n = 5 := by
  obtain ⟨i,_,mx⟩ := exists_max_image univ T.d (show (univ : Sub n).Nonempty from
    ⟨⟨0,by omega⟩,mem_univ _⟩)
  have h := fun j => mx j (mem_univ _)
  rcases possible w hn h with ⟨rfl,a⟩|⟨rfl,a⟩|e|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩
  · exact (three w h a).elim
  · exact (four w h a).elim
  · exact e
  · exact (six w h a).elim
  · exact (seven w h a).elim
  · exact (nine w h a).elim

end Fixed.Table
