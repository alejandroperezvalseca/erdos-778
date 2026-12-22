/- No columns closed before the internal game ends. -/
import Rows.Spare

open Finset
namespace Rows
variable {m : ℕ} {p : Fin m → ℤ} {b : ℤ}

private theorem one_free (h : Profile p 1) :
    Job p univ 1 True false true (fun _ => 0) := by
  obtain ⟨y,hy⟩ := h.low
  have high : ∃ x, p x = 1 := by
    by_contra! h'
    have hh : ∀ x, p x = -1 := fun x => (h.one x).resolve_left (h' x)
    have ht := h.total
    simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    have := h.size
    split at ht <;> omega
  obtain ⟨x,hx⟩ := high
  have ne : x ≠ y := by rintro rfl; omega
  have ec := excess_two p 1 (mem_univ x) (mem_univ y) ne
  rw [hi_unit h.band.1 hx,lo_unit h.band.1 hy] at ec
  have hc := rest_count (mem_univ x) (mem_univ y) ne
  rw [card_univ,Fintype.card_fin] at hc
  have := h.mod_two
  have := h.counts
  have small := even_fit (X:=rest univ x y) h.band (by omega) (by omega)
  have pair := horizontal (p:=p) (b:=1) (P:=True) ne (Or.inl (by omega))
    (fun _ => Or.inr ⟨hy.le,by omega⟩)
  exact (Job.putTwo (mem_univ _) (mem_univ _) ne pair small).relax
    Or.inl (by simp) id

private theorem two_free (h : Profile p 2) :
    Job p univ 2 True false true (fun _ => 1) := by
  obtain ⟨y,hy⟩ := h.low
  have hm := h.mod_two
  by_cases less : excess p 2 univ < 0
  · have ec := excess_erase p 2 (mem_univ y)
    rw [lo_unit h.band.1 hy] at ec
    have hc := card_erase_add_one (mem_univ y)
    rw [card_univ,Fintype.card_fin] at hc
    have small := even_fit (X:=univ.erase y) h.band (by omega) (by omega)
    have pair := vertical (p:=p) (b:=2) (P:=True) (h.band.2 y).2.1 (fun _ => hy.le)
    exact (Job.put (mem_univ _) pair small).relax Or.inl (by simp) id
  · have := h.counts
    have high := has_high h.band (le_of_not_gt less) (mem_univ y) hy
    obtain ⟨x,_,hx⟩ := high
    have hz : ∃ z, p z = 0 := by
      by_contra! hz
      have hh := sign_parity (X:=univ) (p:=p) (b:=2) (by decide)
        (fun z _ => by have := h.two z; have := hz z; omega)
      rw [card_univ,Fintype.card_fin] at hh
      omega
    obtain ⟨z,hz⟩ := hz
    have hi : x ≠ y := by rintro rfl; omega
    have hj : y ≠ z := by rintro rfl; omega
    have hk : x ≠ z := by rintro rfl; omega
    have ec := excess_three p 2 (mem_univ x) (mem_univ y) (mem_univ z) hi hj hk
    rw [hi_unit h.band.1 hx,lo_unit h.band.1 hy,hz,show unit 2 0 = 0 by decide] at ec
    have hc := rest3_count (mem_univ x) (mem_univ y) (mem_univ z) hi hj hk
    rw [card_univ,Fintype.card_fin] at hc
    have small := even_fit (X:=rest3 univ x y z) h.band (by omega) (by omega)
    have cycle := cycle_three (q:=p) hi hj hk hx.le hy.le hz.le
    exact (Job.putThree (mem_univ _) (mem_univ _) (mem_univ _) hi hj hk cycle small).relax
      Or.inl (by simp) id

/-- If the free block has a low, reserve that column vertically. -/
theorem reserve {X : Finset (Fin m)} {q : ℤ} (hb : Band p b) (lo : ∃ y ∈ X, p y = -b)
    (hq : 0 ≤ q) (he : excess p b X + 1 ≤ q) :
    Job p X b True false true (fun _ => q+2) := by
  obtain ⟨y,hy,hy'⟩ := lo
  have ec := excess_erase p b hy
  rw [lo_unit hb.1 hy'] at ec
  have small := fit (X:=X.erase y) hb hq (by omega)
  have col := vertical (p:=p) (P:=True) (hb.2 y).2.1 (fun _ => hy'.le)
  exact (Job.put hy col small).relax Or.inl (by intro i; omega) id

/-- With no prior intervention the second player on the rows can
defend against every profile. -/
theorem free (h : Profile p b) (turn : Bool) :
    Job p univ b True false turn (fun _ => b-1) := by
  apply Job.start
  have hb := h.band.1
  by_cases one : b = 1
  · subst b; exact one_free h
  by_cases two : b = 2
  · subst b; exact two_free h
  obtain ⟨y,hy⟩ := h.low
  have hd := h.counts
  have use := reserve (X:=univ) (q:=1) h.band ⟨y,mem_univ _,hy⟩ (by omega) (by omega)
  apply use.trim
  · intro; omega
  · intro i
    rw [card_univ,Fintype.card_fin]
    have := h.mod_two
    omega

end Rows
