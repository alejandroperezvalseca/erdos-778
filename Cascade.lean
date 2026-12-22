/- Reduce the attack budget linearly before using the two-record recursion.
   The initial reduction costs a multiple of sqrt n per factor of 4. -/
import Prefix

open Finset Erdos778 Star Degree Centers
noncomputable section
namespace PrefixGame

variable {n j T S k D r : ℕ} {a : Record n} {U V Y : Edges (Fin n)} {B d : ℝ}
    {x z : Fin n → ℝ} {e f : Sym2 (Fin n)}

theorem row_reserve (hd : 0 < d)
    (bound : 4*(T:ℝ)*n ≤ (S:ℝ)*d^2) (jt : j ≤ T)
    (ha : Record.Stable d 1 j U a)
    (sub : Y ⊆ pool (Record.active d a) univ) :
    Y.card ≤ S := by
  have hp := pool_size sub
  rw [card_univ,Fintype.card_fin] at hp
  have h₁ : (Y.card:ℝ) ≤ ((Record.active d a).card:ℝ)*n := by exact_mod_cast hp
  have h₂ : (j:ℝ) ≤ T := Nat.cast_le.mpr jt
  suffices (Y.card:ℝ) ≤ S by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d^2 by positivity)
  calc
    _ ≤ ((Record.active d a).card:ℝ)*n*d^2 :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = ((Record.active d a).card:ℝ)*d^2*n := by ring
    _ ≤ 2*((1:ℝ)+1)*j*n :=
      mul_le_mul_of_nonneg_right (ha.count hd le_rfl) (by positivity)
    _ = 4*(j:ℝ)*n := by ring
    _ ≤ 4*(T:ℝ)*n := by gcongr
    _ ≤ _ := bound

/-- Only the counter before activation is charged in this reduction. -/
structure Layer (d B : ℝ) (S j : ℕ) (U Y : Edges (Fin n))
    (x z : Fin n → ℝ) (a : Record n) : Prop where
  first : Record.Ready d 1 j U a
  sub : Y ⊆ pool (Record.active d a) univ
  past : Disjoint Y U
  rest : Safe B (S-Y.card) U z
  cap : ∀ i, z i ≤ B
  over : ∀ i, x i ≤ a.t i + z i

theorem Layer.restrict (h : Layer d B S j U Y x z a)
    (sub : V ⊆ U) : Layer d B S j V Y x z a :=
  ⟨h.first.shrink le_rfl le_rfl sub,h.sub,h.past.mono_right sub,
    h.rest.restrict sub,h.cap,h.over⟩

theorem Layer.safe (h : Layer d B S j U Y x z a)
    (hd : 0 < d) (sub : U ⊆ boardEdges n)
    (bound : 4*(T:ℝ)*n ≤ (S:ℝ)*d^2)
    (fuel : ℕ) (time : j+fuel ≤ T) : Safe (d+B) fuel U x := by
  induction fuel generalizing U Y j x z a with
  | zero => trivial
  | succ k ih =>
    rw [Safe]
    intro V hv f hf
    have r := h.restrict hv
    have bv := hv.trans sub
    have ss := (erase_subset f V).trans bv
    by_cases p : clear (Record.active d a) f
    · have hh := r.first.next f (mem_ord.mpr ⟨hf,clear_reg (bv hf) p⟩)
      constructor
      · intro i
        have le := hh.ok.le i
        rw [charge p] at le
        linarith only [le,h.over i,h.cap i]
      · intro ne
        obtain ⟨e,he,b,eq,ready,le⟩ := hh.respond hd le_rfl ss ne
        have del := (erase_subset e (V.erase f)).trans (erase_subset f V)
        refine ⟨e,he,ih (Y:=Y) (j:=j+1) (a:=b) (z:=z)
          ⟨ready,?_,r.past.mono_right del,r.rest.restrict del,h.cap,?_⟩
          (del.trans bv) (by omega)⟩
        · rw [eq]
          exact h.sub.trans (pool_mono (Record.active_le _ _ _) (Subset.refl _))
        · intro i
          have g := rebate hh.ok ready.stable.ok eq le i
          rw [charge p] at g
          unfold shift
          linarith only [g,h.over i]
    · have no : ¬reg (univ : Finset (Fin n)) f := by
        rintro ⟨i,_,hi⟩
        exact hi (mem_univ i)
      have inside := insert_subset_iff.mpr ⟨in_pool (bv hf) p no,h.sub⟩
      have fit := row_reserve hd bound (show j ≤ T by omega) r.first.stable inside
      have fresh := disjoint_right.mp r.past hf
      rw [card_insert_of_notMem fresh] at fit
      have gap : S-Y.card = (S-(insert f Y).card) + 1 := by
        rw [card_insert_of_notMem fresh]; omega
      have game := r.rest
      rw [gap,Safe] at game
      obtain ⟨le,k'⟩ := game V (Subset.refl _) f hf
      constructor
      · intro i
        linarith only [h.over i,le i,h.first.stable.ok.le i]
      · intro ne
        obtain ⟨e,he,z'⟩ := k' ne
        have del := (erase_subset e (V.erase f)).trans (erase_subset f V)
        refine ⟨e,he,ih (Y:=insert f Y) (j:=j+1) (a:=a) (z:=shift z f e)
          ⟨r.first.shrink le_rfl (Nat.le_succ _) del,inside,?_,z',?_,?_⟩
          (del.trans bv) (by omega)⟩
        · apply disjoint_left.mpr
          intro g h1 h2
          rcases mem_insert.mp h1 with eq|inY
          · subst g
            exact (mem_erase.mp ((erase_subset _ _) h2)).1 rfl
          · exact disjoint_left.mp r.past inY (del h2)
        · intro i
          unfold shift
          exact (sub_le_self _ (show 0 ≤ bit e i by unfold bit; split <;> norm_num)).trans (le i)
        · intro i
          unfold shift
          linarith only [h.over i]

theorem reduce_budget (hk : 0 < k) (nn : 0 ≤ B)
    (bound : 4*(T:ℝ)*n ≤ (S:ℝ)*(k:ℝ)^2) (sub : U ⊆ boardEdges n)
    (small : Safe B S U (fun _ => 0)) (init : ∀ i, x i ≤ 0) :
    Safe ((k:ℝ)+B) T U x := by
  have h : Layer k B S 0 U ∅ x (fun _ => 0) (Record.blank n) := by
    refine ⟨Record.init k hk le_rfl sub,empty_subset _,by simp,
      by simpa using small,fun _ => nn,?_⟩
    intro i
    simpa [Record.blank] using init i
  exact h.safe (by exact_mod_cast hk) sub bound T (by omega)

theorem cascade (hk : 0 < k) (hkn : 16*n ≤ k^2)
    (hD : 0 < D) (hd : 128*(height n + 1) ≤ (D:ℝ)^4)
    (sub : U ⊆ boardEdges n) (init : ∀ i, x i ≤ 0) (p r : ℕ) :
    Safe ((p:ℝ)*k+scale n D r) (4^p * 16^r) U x := by
  induction p generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add,pow_zero,one_mul]
    exact scales hD hd sub init r
  | succ p ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((p:ℝ)*k),add_assoc]
    refine reduce_budget hk (by have := scale_nn n D r; positivity) ?_ sub
      (ih (x:=fun _ => 0) (fun _ => le_rfl)) init
    have h : 16*(n:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hkn
    push_cast
    rw [pow_succ]
    calc
      _ = (4:ℝ)^p*16^r*(16*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Use p initial reductions and then r scales of the two-record strategy. -/
theorem cascade_degree {p : ℕ} (hk : 0 < k) (hkn : 16*n ≤ k^2)
    (hD : 0 < D) (hd : 128*(height n + 1) ≤ (D:ℝ)^4)
    (sub : U ⊆ boardEdges n) (init : ∀ i, x i ≤ 0)
    (time : T ≤ 4^p * 16^r) :
    Protect ((p:ℝ)*k+scale n D r) T U x :=
  ((cascade hk hkn hD hd sub init p r).fewer time).protect

end PrefixGame
