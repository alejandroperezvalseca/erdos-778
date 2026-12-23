/- The complete list of inverse moves on the specified small board. -/
import Star.Gap.Terminal
import Star.Gap.Orbit

open Finset
namespace Star.Gap

inductive Answer
  | keep (index d : ℕ) (u : List ℕ)
  | stop (p : Plan)
  deriving Repr

def Answer.check (L : List Tile) (T : Tile) (pin : Bool) : Answer → Bool
  | .keep i d u => refers L T pin i d u
  | .stop p => T.ok && p.check T.test T.es

/-- Two unused names are supplied for the endpoints of the new edge. -/
def Tile.options (T : Tile) : Links :=
  (List.range (T.n+2)).flatMap fun i =>
    ((List.range (T.n+2)).filter fun j =>
       decide (i < j) && !(T.es.contains (i,j))).map fun j => (i,j)

def walk (L : List Tile) (T : Tile) (pin : Bool) : Links → List Answer → Bool
  | [], [] => true
  | a::as, c::cs => Answer.check L (T.put a) pin c && walk L T pin as cs
  | _, _ => false

def verify (L : List Tile) (T : Tile) (pin : Bool) (C : List Answer) : Bool :=
  T.ok && walk L T pin T.options C

variable {L : List Tile} {T : Tile} {X : Finset ℕ} {pin : Bool} {C : List Answer}

theorem walk_get {as : Links} {a : Link} (h : walk L T pin as C) (ha : a ∈ as) :
    ∃ c, Answer.check L (T.put a) pin c := by
  induction as generalizing C with
  | nil => contradiction
  | cons b bs ih =>
    cases C with
    | nil => contradiction
    | cons c cs =>
      rw [walk,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_,h.1⟩
      · exact ih h.2 ha

theorem mem_options {a : Link} (ha : ordered a) (hb : a.2 < T.n+2) (he : a ∉ T.es) :
    a ∈ T.options := by
  obtain ⟨i,j⟩ := a
  change j < T.n + 2 at hb
  simp only [ordered,decide_eq_true_eq] at ha
  have hh : i < T.n+2 := ha.trans hb
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hh,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  simp [hb,ha,he]

/-- Every legal extension of a checked board is either covered or cannot
    be middle. The extra columns can be arbitrarily numerous. -/
theorem verify_step (h : verify L T pin C) {a : Link}
    (ha : ordered a) (hb : a.2 < T.n+2) (he : a ∉ T.es)
    (hx : Apart (T.n+2) X) (hv : X.card % 2 = 0) (hz : pin = false → X = ∅)
    (m : Middle ((T.pos.pad X).put (edge a))) :
    Listed L ((T.pos.pad X).put (edge a)) := by
  obtain ⟨c,hc⟩ := walk_get (Bool.and_eq_true_iff.mp h).2 (mem_options ha hb he)
  rw [pad_put,← T.pos_put ha] at m ⊢
  cases c with
  | keep i d u => exact refers_sound (index := i) (d := d) (u := u) hc hx hv hz
  | stop p =>
    obtain ⟨ht,hp⟩ := Bool.and_eq_true_iff.mp hc
    exact (rejected (Tile.valid ht) hp hx hv m).elim

/-- For each template test both cases. If the set of spare columns is
    nonempty, first expose two of them and keep the attachment labels. -/
def Covered (L : List Tile) (T : Tile) : Prop :=
  (∃ C, verify L T false C) ∧ (∃ C, verify L T.grow true C)

end Star.Gap
