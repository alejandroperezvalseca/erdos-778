/- Selecting extrema and removing a block of three columns. -/
import Rows.Profile
import Rows.Lift

open Finset
namespace Rows
variable {V : Type*} [DecidableEq V] {p : V → ℤ}
  {X : Finset V} {b : ℤ} {c d : Bool → ℤ} {x y z : V} {P Q : Prop}
  {a t : Bool}

theorem hi_unit {s b : ℤ} (hb : 0 < b) (h : s = b) : unit b s = 1 := by
  unfold unit
  split_ifs <;> omega
theorem lo_unit {s b : ℤ} (hb : 0 < b) (h : s = -b) : unit b s = -1 := by
  unfold unit
  split_ifs <;> omega

omit [DecidableEq V] in
theorem has_high (hp : Band p b) (he : 0 ≤ excess p b X) (hy : y ∈ X)
    (hl : p y = -b) : ∃ x ∈ X, p x = b := by
  by_contra h
  have neg : excess p b X < 0 := by
    apply sum_neg'
    · intro i hi
      have hn : p i ≠ b := fun he => h ⟨i,hi,he⟩
      simp [unit,hn]
      split <;> omega
    · exact ⟨y,hy,by rw [lo_unit hp.1 hl]; omega⟩
  omega

omit [DecidableEq V] in
theorem has_low (he : excess p b X < 0) : ∃ x ∈ X, p x = -b := by
  by_contra h
  exact not_lt.mpr (no_low h) he

omit [DecidableEq V] in
theorem excess_count (p : V → ℤ) (b : ℤ) (X : Finset V) :
    excess p b X =
      (#(X.filter (p · = b)) : ℤ) - #(X.filter (p · = -b)) := by
  simp only [excess,unit,sum_sub_distrib,sum_boole]

/- With just two possible values, size and excess have the same parity. -/
omit [DecidableEq V] in
theorem sign_parity (hb : 0 < b) (h : ∀ x ∈ X, p x = b ∨ p x = -b) :
    X.card % 2 = excess p b X % 2 := by
  have c := card_filter_add_card_filter_not (s:=X) (fun x => p x = b)
  have he : X.filter (fun x => ¬p x = b) = X.filter (fun x => p x = -b) := by
    ext x
    simp only [mem_filter,and_congr_right_iff]
    intro hx
    have := h x hx
    omega
  rw [he] at c
  rw [excess_count]
  omega

abbrev rest3 (X : Finset V) (x y z : V) := (rest X x y).erase z

theorem mem_rest (hz : z ∈ X) (hx : x ≠ z) (hy : y ≠ z) : z ∈ rest X x y := by
  simp [rest,hz,hx.symm,hy.symm]

theorem rest3_count (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hi : x ≠ y) (hj : y ≠ z) (hk : x ≠ z) :
    (rest3 X x y z).card + 3 = X.card := by
  have := rest_count hx hy hi
  have := card_erase_add_one (mem_rest hz hk hj)
  unfold rest3
  omega

theorem excess_three (p : V → ℤ) (b : ℤ) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hi : x ≠ y) (hj : y ≠ z) (hk : x ≠ z) :
    excess p b (rest3 X x y z) + unit b (p x) + unit b (p y) + unit b (p z) =
      excess p b X := by
  have := excess_two p b hx hy hi
  have := excess_erase p b (mem_rest hz hk hj)
  unfold rest3
  omega

theorem Job.putThree (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hi : x ≠ y) (hj : y ≠ z) (hk : x ≠ z)
    (h : Job p {x,y,z} b P a t c)
    (k : Job p (rest3 X x y z) b Q false true d) :
    Job p X b (P ∨ Q) a t (fun i => c i + d i) := by
  have w := Job.join (by simp [rest3,rest] : Disjoint {x,y,z} (rest3 X x y z)) h k
  have he : ({x,y,z} : Finset V) ∪ rest3 X x y z = X := by
    rw [insert_union,insert_union,singleton_union,rest3,insert_erase (mem_rest hz hk hj),
      rest,insert_erase (mem_erase.mpr ⟨hi.symm,hy⟩),insert_erase hx]
  rwa [he] at w

end Rows
