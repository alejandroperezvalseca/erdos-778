/- The hypotheses at the moment when all internal edges have been taken. -/
import Rows.Fit
import Mathlib.Tactic.Ring

open Finset Star Erdos778
namespace Rows
variable {m : ℕ} {p : Fin m → ℤ} {b : ℤ}

structure Profile (p : Fin m → ℤ) (b : ℤ) : Prop where
  size : 3 ≤ m
  band : Band p b
  low : ∃ x, p x = -b
  counts : excess p b univ ≤ 0
  parity : ∀ x, p x % 2 = ((m:ℤ)-1) % 2
  total : ∑ x, p x = if m % 4 < 2 then 0 else -2

theorem Profile.mod_two (hp : Profile p b) : b % 2 = ((m:ℤ)-1) % 2 := by
  obtain ⟨x,hx⟩ := hp.low
  have := hp.parity x
  omega

theorem Profile.few (hp : Profile p b) (hb : b ≤ 2) :
    ∀ x, p x = b * unit b (p x) := by
  intro x
  have := hp.mod_two
  have := hp.parity x
  have := hp.band.2 x
  have := hp.band.1
  unfold unit
  split_ifs <;> simp <;> omega

theorem Profile.count_small (hp : Profile p b) (hb : b ≤ 2) :
    b * excess p b univ = if m % 4 < 2 then 0 else -2 := by
  unfold excess
  rw [mul_sum,←hp.total]
  exact sum_congr rfl fun x _ => (hp.few hb x).symm

theorem Profile.one (hp : Profile p 1) (x : Fin m) : p x = 1 ∨ p x = -1 := by
  have := hp.band.2 x
  have := hp.parity x
  have := hp.mod_two
  omega

theorem Profile.two (hp : Profile p 2) (x : Fin m) :
    p x = 2 ∨ p x = 0 ∨ p x = -2 := by
  have := hp.band.2 x
  have := hp.parity x
  have := hp.mod_two
  omega

theorem Profile.three (hp : Profile p 3) (x : Fin m) :
    p x = 3 ∨ p x = 1 ∨ p x = -1 ∨ p x = -3 := by
  have := hp.band.2 x
  have := hp.parity x
  have := hp.mod_two
  omega

/-- Parity of the number of moves in the complete graph. -/
theorem board_parity (hm : 3 ≤ m) :
    (boardEdges m).card % 2 = if m % 4 < 2 then 0 else 1 := by
  rw [card_boardEdges,Nat.choose_two_right]
  let q := m / 4
  rcases (show m = 4*q ∨ m = 4*q+1 ∨ m = 4*q+2 ∨ m = 4*q+3 by unfold q; omega)
    with hh|hh|hh|hh
  · have h : m * (m-1) = 4 * (q * (m-1)) := by
      conv => lhs; lhs; rw [hh]
      ring
    rw [h]; split <;> omega
  · have h : m * (m-1) = 4 * (m * q) := by rw [show m-1=4*q by omega]; ring
    rw [h]; split <;> omega
  · have h : m * (m-1) = 4 * (q * (m-1) + 2*q) + 2 := by
      rw [show m-1=4*q+1 by omega,hh]; ring
    rw [h]; split <;> omega
  · have h : m * (m-1) = 4 * (q * (m-1) + 3*q + 1) + 2 := by
      rw [show m-1=4*q+2 by omega,hh]; ring
    rw [h]; split <;> omega

theorem signed_sum {R : Edges (Fin m)} (hm : 3 ≤ m) (hr : R ⊆ boardEdges m)
    (hc : R.card = (boardEdges m).card / 2) :
    ∑ x, bias R x = if m % 4 < 2 then 0 else -2 := by
  have h : (m:ℤ) * m - m = 2 * ((boardEdges m).card : ℤ) := by
    have f (x : Fin m) : bias (boardEdges m) x = (m:ℤ)-1 := by
      have := score_full x
      unfold bias
      omega
    have e := total (R:=boardEdges m) (Subset.refl _)
    simp only [f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sub,mul_one] at e
    omega
  rw [total hr]
  have := board_parity hm
  split_ifs at * <;> omega

theorem profile {R : Edges (Fin m)} (hm : 3 ≤ m) (hr : R ⊆ boardEdges m)
    (hc : R.card = (boardEdges m).card / 2) (hg : Good (bias R)) :
    ∃ b, Profile (bias R) b := by
  obtain ⟨b,hb,hl,h,ht⟩ := hg
  refine ⟨b,hm,⟨hb,?_⟩,hl,?_,?_,signed_sum hm hr hc⟩
  · intro x
    refine ⟨(h x).1,(h x).2,?_⟩
    obtain ⟨y,hy⟩ := hl
    have hx := (h x).2
    unfold bias at *
    omega
  · unfold excess unit
    rw [sum_sub_distrib,sum_boole,sum_boole]
    omega
  · intro x
    unfold bias
    omega

end Rows
