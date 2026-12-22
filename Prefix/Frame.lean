/- The two records are independent. In the first we only pay for
   the inactive counters, using the second to handle all other attacks
   except for a small residual set. -/
import Prefix.Reserve

open Finset Erdos778 Star Degree Centers
noncomputable section
namespace PrefixGame

variable {n j T S : ℕ} {a b a' : Record n} {U V D : Edges (Fin n)} {B d L : ℝ}
    {x z : Fin n → ℝ} {e f : Sym2 (Fin n)}

lemma charge (p : clear (Record.active d a) f) (i : Fin n) :
    (Record.change d a (bit f)).t i = a.t i + bit f i := by
  by_cases hi : i ∈ Record.active d a
  · have no : i ∉ f := fun hf => p i hf hi
    simp [Record.change,outChange,hi,bit,no]
  · simp only [Record.change,outChange,ite_eq_right hi]

lemma rebate (ha : Record.legal d a) (hb : Record.legal d a')
    (eq : Record.active d a' = Record.active d a)
    (le : ∀ i, a.t i + a.u i - bit e i ≤ a'.t i + a'.u i) (i : Fin n) :
    a.t i - bit e i ≤ a'.t i := by
  by_cases hi : i ∈ Record.active d a
  · have hi' : i ∈ Record.active d a' := eq.symm ▸ hi
    rw [Record.mem_active.mp hi,Record.mem_active.mp hi']
    exact sub_le_self _ (by unfold bit; split <;> norm_num)
  · have hi' : i ∉ Record.active d a' := by rwa [eq]
    have hu := (ha i).2 (mt Record.mem_active.mpr hi)
    have hu' := (hb i).2 (mt Record.mem_active.mpr hi')
    simpa [hu,hu'] using le i

def total (d L B : ℝ) (n : ℕ) := 2*d + bound (d/L) n 1 + B

structure Frame (d L B : ℝ) (S j : ℕ) (U D : Edges (Fin n))
    (x z : Fin n → ℝ) (a b : Record n) : Prop where
  first : Record.Ready d 1 j U a
  second : Record.Ready d L j U b
  sub : D ⊆ pool (Record.active d a) (Record.active d b)
  past : Disjoint D U
  rest : Safe B (S-D.card) U z
  cap : ∀ i, z i ≤ B
  over : ∀ i, x i ≤ a.t i + b.t i + b.u i + z i

theorem Frame.restrict (h : Frame d L B S j U D x z a b)
    (hL : 1 ≤ L) (sub : V ⊆ U) : Frame d L B S j V D x z a b :=
  ⟨h.first.shrink le_rfl le_rfl sub,h.second.shrink hL le_rfl sub,h.sub,
    h.past.mono_right sub,h.rest.restrict sub,h.cap,h.over⟩

def Step (d L B : ℝ) (S j : ℕ) (U : Edges (Fin n)) (x : Fin n → ℝ)
    (f : Sym2 (Fin n)) : Prop :=
  (∀ i, x i + bit f i ≤ total d L B n) ∧
  ((U.erase f).Nonempty → ∃ e ∈ U.erase f, ∃ D' z' a' b',
    Frame d L B S (j+1) ((U.erase f).erase e) D' (shift x f e) z' a' b')

theorem Frame.pure (h : Frame d L B S j U D x z a b)
    (hd : 0 < d) (hL : 1 ≤ L) (sub : U ⊆ boardEdges n)
    (hf : f ∈ U) (p : clear (Record.active d a) f) : Step d L B S j U x f := by
  have hh := h.first.next f (mem_ord.mpr ⟨hf,clear_reg (sub hf) p⟩)
  have ss := (erase_subset f U).trans sub
  constructor
  · intro i
    have le := hh.ok.le i
    rw [charge p] at le
    unfold total
    linarith only [le,h.over i,h.second.stable.ok.le i,h.second.stable.cap i,h.cap i]
  · intro ne
    obtain ⟨e,he,r,eq,ready,le⟩ := hh.respond hd le_rfl ss ne
    have del := (erase_subset e (U.erase f)).trans (erase_subset f U)
    refine ⟨e,he,D,z,r,b,ready,h.second.shrink hL (Nat.le_succ _) del,?_,
      h.past.mono_right del,h.rest.restrict del,h.cap,?_⟩
    · rw [eq]
      exact h.sub.trans (pool_mono (Record.active_le _ _ _) (Subset.refl _))
    · intro i
      have g := rebate hh.ok ready.stable.ok eq le i
      rw [charge p] at g
      unfold shift
      linarith only [g,h.over i]

theorem Frame.cross (h : Frame d L B S j U D x z a b)
    (hd : 0 < d) (hL : 1 ≤ L) (sub : U ⊆ boardEdges n)
    (hf : f ∈ U) (p : reg (Record.active d b) f) : Step d L B S j U x f := by
  have hh := h.second.next f (mem_ord.mpr ⟨hf,p⟩)
  have ss := (erase_subset f U).trans sub
  constructor
  · intro i
    have le := add_le_add (hh.ok.le i) (hh.cap i)
    rw [Record.score_change] at le
    unfold total
    linarith only [le,h.over i,h.first.stable.ok.le i,h.cap i]
  · intro ne
    obtain ⟨e,he,r,eq,ready,le⟩ := hh.respond hd hL ss ne
    have del := (erase_subset e (U.erase f)).trans (erase_subset f U)
    refine ⟨e,he,D,z,a,r,h.first.shrink le_rfl (Nat.le_succ _) del,ready,?_,
      h.past.mono_right del,h.rest.restrict del,h.cap,?_⟩
    · rw [eq]
      exact h.sub.trans (pool_mono (Subset.refl _) (Record.active_le _ _ _))
    · intro i
      specialize le i
      rw [Record.score_change] at le
      unfold shift
      linarith only [le,h.over i]

end PrefixGame
