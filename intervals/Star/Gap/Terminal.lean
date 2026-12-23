/- Check the final inequalities of each transversal with integers. -/
import Star.Gap.Plan
import Star.Gap.Pad

open Finset
namespace Star.Gap

theorem score_bound (L : Links) (i : ℕ) :
    score (cells L) i ≤ (pts L).count i := by
  induction L with
  | nil => simp [pts]
  | cons a L ih =>
    rw [cells_cons]
    change score (insert (edge a) (cells L)) i ≤ (a.1::a.2::pts L).count i
    have h := score_insert (cells L) (edge a) i
    by_cases h1 : a.1 = i
    · simp [List.count_cons,h1]; omega
    by_cases h2 : a.2 = i
    · simp [List.count_cons,h2]; omega
    have ni : i ∉ edge a := by simp [edge,Ne.symm h1,Ne.symm h2]
    rw [score_insert_of_notMem ni]
    simpa [List.count_cons,h1,h2] using ih

def Tile.value (T : Tile) (A : Links) (i : ℕ) : ℤ :=
  (if T.red then (T.marks.count i : ℤ) else ((pts T.es).count i : ℤ) - T.marks.count i)
    - (pts A).count i

def Tile.test (T : Tile) (A : Links) : Bool :=
  let v := T.value A
  let k := T.pos.k
  (List.range T.n).any fun w =>
    decide (k+1 ≤ v w) && (List.range T.n).all fun i => decide (k ≤ v w + v i)

theorem Tile.Valid.lower {T : Tile} (ht : T.Valid) {A : Cells} {s : Links}
    (hs : A ⊆ cells s) (i : ℕ) : T.value s i ≤ gain T.pos.margin A i := by
  have b := (score_mono hs i).trans (score_bound s i)
  simp only [Tile.value,Pos.margin,Tile.pos,gain,degree_pts ht.nodup ht.ord]
  omega

theorem checked {T : Tile} {C : Plan} (ht : T.Valid) (h : C.check T.test T.es) :
    Play true T.pos.free false (Bound T.pos.k T.pos.margin) := by
  have play := Plan.sound (distinct ht) h
  apply play.weaken
  rintro A sub ⟨L,hL,sa⟩
  simp only [Tile.test,List.any_eq_true,List.all_eq_true,List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hL
  obtain ⟨w,_,hw,hi⟩ := hL
  have hh := hw.trans (ht.lower sa w)
  refine ⟨w,hh,fun i => ?_⟩
  by_cases hn : i < T.n
  · exact (hi i hn).trans (add_le_add (ht.lower sa w) (ht.lower sa i))
  have hs : i ∉ range T.n := by simpa using hn
  have ze := score_out ht.inside.1 hs
  have za := score_out (sub.trans ht.inside.1) hs
  have e : gain T.pos.margin A i = 0 := by
    simp [gain,Pos.margin,ze,za,ht.inside.2 i (by omega)]
  rw [e]
  omega

theorem rejected {T : Tile} {C : Plan} {X : Finset ℕ}
    (ht : T.Valid) (h : C.check T.test T.es) (hx : Apart T.n X) (he : X.card % 2 = 0) :
    ¬ Middle (T.pos.pad X) :=
  extend_bound ht.two ht.inside hx he (checked ht h)

end Star.Gap
