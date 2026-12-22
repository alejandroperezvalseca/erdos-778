/- One column closed. Cases when blue has the first move on the rest. -/
import Rows.Free

open Finset
namespace Rows
variable {m : ℕ} {p : Fin m → ℤ} {b : ℤ} {x : Fin m}

/-- The row that has already received a red mark starts at 2, the other at 0. -/
def cap (b : ℤ) (i j : Bool) : ℤ := if j = i then b-2 else b

theorem frozen_count (hp : Profile p b) (x : Fin m) :
    excess p b (univ.erase x) ≤ 1 := by
  have he := excess_erase p b (mem_univ x)
  have := hp.counts
  unfold unit at he
  split_ifs at he <;> omega

theorem open_count (hp : Profile p b) (h : p x ≠ -b) :
    excess p b (univ.erase x) ≤ 0 := by
  have he := excess_erase p b (mem_univ x)
  have := hp.counts
  unfold unit at he
  split_ifs at he <;> omega

theorem open_low (hp : Profile p b) (h : p x ≠ -b) :
    ∃ y ∈ univ.erase x, p y = -b := by
  obtain ⟨y,hy⟩ := hp.low
  exact ⟨y,mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩,hy⟩

theorem cap_parity (hp : Profile p b) (x : Fin m) (i j : Bool) :
    cap b i j % 2 = ((univ.erase x).card : ℤ) % 2 := by
  have hc := card_erase_add_one (mem_univ x)
  rw [card_univ,Fintype.card_fin] at hc
  have := hp.mod_two
  unfold cap
  split <;> omega

private theorem leading (hp : Profile p b) (x : Fin m) (i : Bool)
    (y : Fin m) (hy : y ∈ univ.erase x)
    (hl : p x ≠ -b → p y ≤ -b)
    (ht : excess p b ((univ.erase x).erase y) ≤ b-1) :
    Job p (univ.erase x) b (p x ≠ -b) false false (cap b i) := by
  have hb := hp.band.1
  have c := fit hp.band (by omega) ht
  have t := vertical_first y i (p:=p) (hp.band.2 y).2.1 hl
  have j := Job.put hy t c
  have k := j.relax (Q:=p x ≠ -b) (d:=fun j => cap b i j + 1)
    Or.inl (by intro j; unfold cap; split <;> omega) id
  exact k.trim (fun _ => le_rfl) (cap_parity hp x i)

/-- Blue can spend its opening on a vertical column whenever it is needed. -/
theorem first_row (hp : Profile p b) (x : Fin m) (i : Bool) (hm : m % 4 < 2) :
    Job p (univ.erase x) b (p x ≠ -b) false false (cap b i) := by
  have hc := frozen_count hp x
  have hb := hp.band.1
  by_cases lo : p x = -b
  · by_cases hi : ∃ y ∈ univ.erase x, p y = b
    · obtain ⟨y,hy,hy'⟩ := hi
      have he := excess_erase p b hy
      rw [hi_unit hb hy'] at he
      exact leading hp x i y hy (fun h => (h lo).elim) (by omega)
    · have hq := no_high hi
      have gt : 2 ≤ b := by
        by_contra! h
        have hn := hp.count_small (by omega)
        rw [ite_eq_left hm,show b = 1 by omega,one_mul] at hn
        have he := excess_erase p b (mem_univ x)
        rw [lo_unit hb lo] at he
        rw [show b = 1 by omega] at he hq
        omega
      have j := (fit hp.band (q:=0) le_rfl hq).start false
      have k := j.relax (Q:=p x ≠ -b) (d:=fun j => cap b i j+1)
        (fun h => h lo) (by intro j; unfold cap; split <;> omega) id
      exact k.trim (fun _ => le_rfl) (cap_parity hp x i)
  · obtain ⟨y,hy,hy'⟩ := open_low hp lo
    have hu := open_count hp lo
    have he := excess_erase p b hy
    rw [lo_unit hb hy'] at he
    apply leading hp x i y hy (fun _ => hy'.le)
    by_cases h : b = 1
    · subst b
      have hx := (hp.one x).resolve_right lo
      have hw := excess_erase p 1 (mem_univ x)
      rw [hi_unit hb hx] at hw
      have := hp.counts
      omega
    · omega

end Rows
