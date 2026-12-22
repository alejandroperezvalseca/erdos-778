/- One column closed. Cases when red starts on the remaining columns. -/
import Rows.Lead

open Finset
namespace Rows
variable {m : ℕ} {p : Fin m → ℤ} {b : ℤ}

private theorem choose_one (hp : Profile p 1) (x : Fin m) (hm : ¬m % 4 < 2) :
    ∃ y ∈ univ.erase x, excess p 1 ((univ.erase x).erase y) ≤ -2 := by
  have he := hp.count_small (by decide)
  rw [ite_eq_right hm, one_mul] at he
  have hx := excess_erase p 1 (mem_univ x)
  rcases hp.one x with h|h
  · rw [hi_unit hp.band.1 h] at hx
    obtain ⟨y,hy,hy'⟩ := has_low (show excess p 1 (univ.erase x) < 0 by omega)
    have hy'' := excess_erase p 1 hy
    rw [lo_unit hp.band.1 hy'] at hy''
    exact ⟨y,hy,by omega⟩
  · rw [lo_unit hp.band.1 h] at hx
    have hh : ∃ y ∈ univ.erase x, p y = 1 := by
      by_contra h'
      have all (z : Fin m) : p z = -1 := by
        by_cases hz : z = x
        · exact hz ▸ h
        · exact (hp.one z).resolve_left fun he => h' ⟨z,mem_erase.mpr ⟨hz,mem_univ z⟩,he⟩
      have ht := hp.total
      rw [ite_eq_right hm] at ht
      simp only [all,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
      have := hp.size
      omega
    obtain ⟨y,hy,hy'⟩ := hh
    have hy'' := excess_erase p 1 hy
    rw [hi_unit hp.band.1 hy'] at hy''
    exact ⟨y,hy,by omega⟩

private theorem follow_one (hp : Profile p 1) (x : Fin m) (i : Bool)
    (hm : ¬m % 4 < 2) :
    Job p (univ.erase x) 1 (p x ≠ -1) true true (cap 1 i) := by
  obtain ⟨a,ha,ha'⟩ := choose_one hp x hm
  obtain ⟨y,hy,hy'⟩ := has_low (show excess p 1 ((univ.erase x).erase a) < 0 by omega)
  have he := excess_erase p 1 hy
  rw [lo_unit hp.band.1 hy'] at he
  obtain ⟨z,hz,hz'⟩ := has_low (show excess p 1 (rest (univ.erase x) a y) < 0 by
    unfold rest; omega)
  have hq := excess_erase p 1 hz
  rw [lo_unit hp.band.1 hz'] at hq
  obtain ⟨hzy,hz0⟩ := mem_erase.mp hz
  obtain ⟨hza,hz0⟩ := mem_erase.mp hz0
  obtain ⟨hya,hy0⟩ := mem_erase.mp hy
  have hc := rest3_count ha hy0 hz0 hya.symm hzy.symm hza.symm
  have hw := card_erase_add_one (mem_univ x)
  rw [card_univ,Fintype.card_fin] at hw
  have := hp.mod_two
  have small := even_fit (X:=rest3 (univ.erase x) a y z) hp.band (by omega)
    (by unfold rest3 rest at *; omega)
  have three := asymmetric_three (q:=p) hya.symm hzy.symm hza.symm i
    (hp.band.2 a).2.1 hy'.le hz'.le
  apply (Job.putThree ha hy0 hz0 hya.symm hzy.symm hza.symm three small).relax
  · exact fun _ => Or.inl trivial
  · intro j; unfold cap; split <;> omega
  · exact id

private theorem zero_or_low (hp : Profile p 2) {X : Finset (Fin m)}
    (hc : X.card % 2 = 1) (he : excess p 2 X ≤ 0) :
    ∃ z ∈ X, p z ≤ 0 ∧ excess p 2 (X.erase z) ≤ 0 := by
  by_cases h : excess p 2 X < 0
  · obtain ⟨z,hz,hz'⟩ := has_low h
    have ee := excess_erase p 2 hz
    rw [lo_unit hp.band.1 hz'] at ee
    exact ⟨z,hz,by omega,by omega⟩
  · have hs : ∃ z ∈ X, p z = 0 := by
      by_contra! h'
      have := sign_parity hp.band.1 (X:=X) (p:=p)
        (fun z hz => by have := hp.two z; have := h' z hz; omega)
      omega
    obtain ⟨z,hz,hz'⟩ := hs
    have ee := excess_erase p 2 hz
    rw [hz', show unit 2 0 = 0 by decide] at ee
    exact ⟨z,hz,hz'.le,by omega⟩

private theorem follow_two (hp : Profile p 2) (x : Fin m) (i : Bool)
    (hm : ¬m % 4 < 2) :
    Job p (univ.erase x) 2 (p x ≠ -2) false true (cap 2 i) := by
  have he := hp.count_small (by decide)
  rw [ite_eq_right hm] at he
  have hx := excess_erase p 2 (mem_univ x)
  have hc := card_erase_add_one (mem_univ x)
  rw [card_univ,Fintype.card_fin] at hc
  have := hp.mod_two
  by_cases lo : p x = -2
  · rw [lo_unit hp.band.1 lo] at hx
    have small := even_fit (X:=univ.erase x) hp.band (by omega) (by omega)
    exact small.relax (fun h => h lo) (by intro j; unfold cap; split <;> omega) id
  · have neg : excess p 2 (univ.erase x) < 0 := by
      unfold unit at hx
      split_ifs at hx <;> omega
    obtain ⟨y,hy,hy'⟩ := has_low neg
    have ey := excess_erase p 2 hy
    rw [lo_unit hp.band.1 hy'] at ey
    have cy := card_erase_add_one hy
    obtain ⟨z,hz,hz',ez⟩ := zero_or_low hp (X:=(univ.erase x).erase y)
      (by omega) (by omega)
    have cz := card_erase_add_one hz
    obtain ⟨hzy,hz0⟩ := mem_erase.mp hz
    have small := even_fit (X:=rest (univ.erase x) y z) hp.band
      (by unfold rest; omega) ez
    have pair := horizontal (p:=p) (b:=2) (P:=True) hzy.symm (Or.inl (by omega))
      (fun _ => Or.inl ⟨hy'.le,by omega⟩)
    exact (Job.putTwo hy hz0 hzy.symm pair small).relax
      (fun _ => Or.inl trivial) (by intro j; unfold cap; split <;> omega) id

private theorem minus_one (hp : Profile p 3) (x : Fin m) (hm : ¬m % 4 < 2)
    (ht : excess p 3 univ = 0) :
    ∃ z ∈ univ.erase x, p z = -1 := by
  by_contra! h
  have ht' := hp.total
  rw [ite_eq_right hm] at ht'
  have he : ∑ z, (p z - 3 * unit 3 (p z)) = -2 := by
    rw [sum_sub_distrib,←mul_sum,ht',show ∑ z, unit 3 (p z) = 0 from ht]
    decide
  have he' := sum_erase_add (s:=univ) (fun z => p z - 3 * unit 3 (p z)) (mem_univ x)
  have nonneg : 0 ≤ ∑ z ∈ univ.erase x, (p z - 3 * unit 3 (p z)) := by
    apply sum_nonneg
    intro z hz
    have := h z hz
    have := hp.three z
    unfold unit
    split_ifs <;> omega
  have hx : -1 ≤ p x - 3 * unit 3 (p x) := by
    have := hp.three x
    unfold unit
    split_ifs <;> omega
  omega

private theorem follow_large (hp : Profile p b) (x : Fin m) (i : Bool)
    (hm : ¬m % 4 < 2) (hb : 3 ≤ b) :
    Job p (univ.erase x) b (p x ≠ -b) false true (cap b i) := by
  have hc := frozen_count hp x
  by_cases lo : p x = -b
  · have t := fit hp.band (q:=1) (by omega) hc
    exact (t.relax (Q:=p x ≠ -b) (d:=fun _ => 2) (fun h => h lo)
      (by intro; omega) id).trim (by intro j; unfold cap; split <;> omega) (cap_parity hp x i)
  have hu := open_count hp lo
  by_cases h : excess p b (univ.erase x) + 1 ≤ b-3
  · have j := reserve hp.band (open_low hp lo) (by omega : 0 ≤ b-3) h
    exact (j.relax (Q:=p x ≠ -b) (d:=fun _ => b-1) (fun _ => trivial)
      (by intro; omega) id).trim (by intro j; unfold cap; split <;> omega) (cap_parity hp x i)
  have b3 : b = 3 := by omega
  subst b
  have hx := excess_erase p 3 (mem_univ x)
  have eq : excess p 3 univ = 0 := by
    have := hp.counts
    unfold unit at hx
    split_ifs at hx <;> omega
  obtain ⟨z,hz,hz'⟩ := minus_one hp x hm eq
  obtain ⟨y,hy,hy'⟩ := open_low hp lo
  have ne : y ≠ z := by rintro rfl; omega
  have he := excess_two p 3 hy hz ne
  rw [lo_unit hp.band.1 hy',hz',show unit 3 (-1) = 0 by decide] at he
  have small := fit (X:=rest (univ.erase x) y z) hp.band (q:=1) (by omega) (by omega)
  have pair := horizontal (p:=p) (b:=3) (P:=True) ne (Or.inl (by omega))
    (fun _ => Or.inl ⟨hy'.le,by omega⟩)
  have j := Job.putTwo hy hz ne pair small
  exact (j.relax (Q:=p x ≠ -3) (d:=fun _ => 2) (fun _ => Or.inl trivial)
    (by intro; omega) id).trim (by intro j; unfold cap; split <;> omega) (cap_parity hp x i)

/-- The response if Red starts after the one closed column. -/
theorem follow_row (hp : Profile p b) (x : Fin m) (i : Bool) (hm : ¬m % 4 < 2) :
    Job p (univ.erase x) b (p x ≠ -b) true true (cap b i) := by
  have := hp.band.1
  by_cases one : b = 1
  · subst b; exact follow_one hp x i hm
  by_cases two : b = 2
  · subst b; exact (follow_two hp x i hm).relax id (fun _ => le_rfl) (fun _ => rfl)
  exact (follow_large hp x i hm (by omega)).relax id (fun _ => le_rfl) (fun _ => rfl)

end Rows
