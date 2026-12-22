/- Counting the vertical columns needed after matching opposite extremes. -/
import Rows.Pieces

open Finset
namespace Rows
variable {V : Type*} [DecidableEq V] {p : V → ℤ}
  {X Y : Finset V} {b q : ℤ} {c d : Bool → ℤ} {x y : V} {P Q : Prop}
  {a t : Bool}

def unit (b s : ℤ) : ℤ :=
  (if s = b then 1 else 0) - (if s = -b then 1 else 0)

def excess (p : V → ℤ) (b : ℤ) (X : Finset V) : ℤ := ∑ x ∈ X, unit b (p x)

def Band (p : V → ℤ) (b : ℤ) : Prop :=
  0 < b ∧ ∀ x, -b ≤ p x ∧ p x ≤ b ∧ (p x = b ∨ p x ≤ b-2)

omit [DecidableEq V] in
theorem no_high (h : ¬∃ x ∈ X, p x = b) : excess p b X ≤ 0 := by
  apply sum_nonpos
  intro i hi
  have hn : p i ≠ b := fun he => h ⟨i,hi,he⟩
  simp [unit,hn]
  split <;> omega

omit [DecidableEq V] in
theorem no_low (h : ¬∃ x ∈ X, p x = -b) : 0 ≤ excess p b X := by
  apply sum_nonneg
  intro i hi
  have hn : p i ≠ -b := fun he => h ⟨i,hi,he⟩
  simp [unit,hn]
  split <;> omega

theorem excess_erase (p : V → ℤ) (b : ℤ) (hx : x ∈ X) :
    excess p b (X.erase x) + unit b (p x) = excess p b X :=
  sum_erase_add _ _ hx

abbrev rest (X : Finset V) (x y : V) := (X.erase x).erase y

theorem rest_sub (X : Finset V) (x y : V) : rest X x y ⊆ X :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem rest_count (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    (rest X x y).card + 2 = X.card := by
  have h := card_erase_add_one hx
  have h' := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hy⟩)
  unfold rest
  omega

theorem excess_two (p : V → ℤ) (b : ℤ) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    excess p b (rest X x y) + unit b (p x) + unit b (p y) = excess p b X := by
  have := excess_erase p b hx
  have := excess_erase p b (mem_erase.mpr ⟨hne.symm,hy⟩)
  unfold rest
  omega

theorem Job.put (hx : x ∈ X) (h : Job p {x} b P a t c)
    (k : Job p (X.erase x) b Q false true d) :
    Job p X b (P ∨ Q) a t (fun i => c i + d i) := by
  have w := Job.join (by simp : Disjoint {x} (X.erase x)) h k
  rwa [singleton_union,insert_erase hx] at w

theorem Job.putTwo (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (h : Job p {x,y} b P a t c)
    (k : Job p (rest X x y) b Q false true d) :
    Job p X b (P ∨ Q) a t (fun i => c i + d i) := by
  have w := Job.join (by simp [rest] : Disjoint {x,y} (rest X x y)) h k
  have he : ({x,y} : Finset V) ∪ rest X x y = X := by
    rw [insert_union,singleton_union,rest,insert_erase (mem_erase.mpr ⟨hne.symm,hy⟩),
      insert_erase hx]
  rwa [he] at w

theorem Job.trim (h : Job p X b P false t c) (l : ∀ i, c i ≤ d i + 1)
    (par : ∀ i, d i % 2 = (X.card : ℤ) % 2) : Job p X b P false t d := by
  apply Star.Play.weaken h
  rintro A _ ⟨ha,hx,k,hk,hm,hr,hw⟩
  have kz : k = 0 := by
    by_contra ht
    have := hm (by omega)
    contradiction
  refine ⟨ha,hx,k,hk,hm,?_,hw⟩
  intro i
  have hh := hr i
  have := l i
  have := par i
  unfold shift at *
  omega

/-- All columns can be dealt with at cost q plus possibly a final leftover.
No persistent low is required here. -/
theorem fit (hb : Band p b) (hq : 0 ≤ q) (hk : excess p b X ≤ q) :
    Job p X b False false true (fun _ => q+1) := by
  induction X using Finset.strongInductionOn generalizing q with
  | _ X ih =>
    by_cases hi : ∃ x ∈ X, p x = b
    · obtain ⟨x,hx,hix⟩ := hi
      have ex : unit b (p x) = 1 := by
        have := hb.1
        unfold unit
        split_ifs <;> omega
      by_cases lo : ∃ y ∈ X, p y = -b
      · obtain ⟨y,hy,hiy⟩ := lo
        have ne : x ≠ y := by rintro rfl; have := hb.1; omega
        have ey : unit b (p y) = -1 := by
          have := hb.1
          unfold unit
          split_ifs <;> omega
        have ht := excess_two p b hx hy ne
        have sub : rest X x y ⊂ X := lt_of_le_of_lt (erase_subset _ _) (erase_ssubset hx)
        have hw := ih _ sub hq (by omega)
        have hw' := horizontal (p:=p) (b:=b) (P:=False) ne (Or.inl (by omega)) False.elim
        exact (Job.putTwo hx hy ne hw' hw).relax False.elim (by simp) id
      · have ht := excess_erase p b hx
        have ho := no_low (X:=X.erase x) (p:=p) (b:=b)
          (fun ⟨y,hy,he⟩ => lo ⟨y,(erase_subset _ _) hy,he⟩)
        have hw := ih _ (erase_ssubset hx) (q:=q-1) (by omega) (by omega)
        have hw' := vertical (p:=p) (b:=b) (P:=False) (hb.2 x).2.1 False.elim
        exact (Job.put hx hw' hw).relax False.elim (by intro i; omega) id
    · have hsmall (x : V) (hx : x ∈ X) : p x ≤ b-2 :=
        (hb.2 x).2.2.resolve_left (fun h => hi ⟨x,hx,h⟩)
      by_cases hx : 1 < X.card
      · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hx
        have sub : rest X x y ⊂ X := lt_of_le_of_lt (erase_subset _ _) (erase_ssubset hx)
        have ho := no_high (X:=rest X x y) (p:=p) (b:=b)
          (fun ⟨z,hz,he⟩ => hi ⟨z,rest_sub _ _ _ hz,he⟩)
        have hw := ih _ sub hq (ho.trans hq)
        have hw' := horizontal (p:=p) (b:=b) (P:=False) ne
          (Or.inr ⟨hsmall x hx,hsmall y hy⟩) False.elim
        exact (Job.putTwo hx hy ne hw' hw).relax False.elim (by simp) id
      · by_cases ne : X.Nonempty
        · have hc : X.card = 1 := by have := card_pos.mpr ne; omega
          obtain ⟨x,rfl⟩ := card_eq_one.mp hc
          exact (vertical (p:=p) (P:=False) (hb.2 x).2.1 False.elim).relax
            id (by intro i; omega) id
        · rw [not_nonempty_iff_eq_empty.mp ne]
          exact (vacant p b).relax id (by intro i; omega) id

/-- In particular, when the block has even size and enough lows we can
keep both row sums at most zero. -/
theorem even_fit (hb : Band p b) (he : X.card % 2 = 0) (hk : excess p b X ≤ 0) :
    Job p X b False false true (fun _ => 0) := by
  apply (fit hb le_rfl hk).trim
  · intro; simp
  · intro; dsimp; omega

end Rows
