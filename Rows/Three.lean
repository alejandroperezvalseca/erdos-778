/- The two small answer tables. All branches use kernel reduction. -/
import Rows.Pieces

open Finset Star
namespace Rows
namespace Three

abbrev Cell := Bool × Fin 3

structure Reply where
  take : Cell
  l : Cell
  r : Cell
  a : Cell
  b : Cell

def pick (c d : Cell) (i : Bool) : Cell := if i then c else d

abbrev Valid (e : Cell) (g : Reply) : Prop :=
  g.take ≠ e ∧
  ((grid (univ : Finset (Fin 3))).erase e).erase g.take =
    ({g.l,g.r} : Marks (Fin 3)) ∪ {g.a,g.b} ∧
  g.l ≠ g.r ∧ g.a ≠ g.b ∧
  Disjoint ({g.l,g.r} : Marks (Fin 3)) {g.a,g.b}

abbrev Check (p : Fin 3 → ℤ) (b : ℤ) (extra : Bool)
    (c : Bool → ℤ) (A : Marks (Fin 3)) : Prop :=
  (∀ x, level p A x ≤ b ∨ ∃ y, level p A x + level p A y ≤ 0) ∧
  ∃ k : Bool, (k = true → extra = true) ∧
    (∀ i, shift univ A i ≤ c i + (if k then 2 else 0)) ∧
    (∃ y, level p A y ≤ -b - (if k then 2 else 0))

abbrev Table (p : Fin 3 → ℤ) (b : ℤ) (extra : Bool)
    (c : Bool → ℤ) (f : Cell → Reply) : Prop :=
  ∀ e : Cell, Valid e (f e) ∧ ∀ i j : Bool,
    Check p b extra c {e, pick (f e).l (f e).r i, pick (f e).a (f e).b j}

theorem run {p : Fin 3 → ℤ} {b : ℤ} {extra : Bool}
    {c : Bool → ℤ} {f : Cell → Reply} (h : Table p b extra c f) :
    Job p univ b True extra true c := by
  have res {A} (k : Check p b extra c A) : Result p univ b True extra c A := by
    obtain ⟨col,d,hk,hr,y,hy⟩ := k
    refine ⟨by intro z _; simp,?_,if d then 2 else 0,by split <;> omega,?_,
      hr,fun _ => ⟨y,mem_univ _,hy⟩⟩
    · intro x _
      exact (col x).imp_right fun ⟨z,hz⟩ => ⟨z,mem_univ _,hz⟩
    · intro h
      cases d
      · simp at h
      · exact hk rfl
  apply Play.attack (by exact ⟨(true,0),by simp⟩)
  intro e _
  obtain ⟨⟨he,eq,hl,hr,hd⟩,q⟩ := h e
  apply Play.take (x:=(f e).take) (by simp [he])
  rw [eq]
  apply two hl hr hd
  · exact res (q true true)
  · exact res (q true false)
  · exact res (q false true)
  · exact res (q false false)

def cycle (e : Cell) : Reply :=
  let i := e.1
  let j := !i
  let x := e.2
  let y := x + 1
  let z := x + 2
  ⟨(i,y),(j,x),(j,y),(i,z),(j,z)⟩

def first (x : Fin 3) : ℤ := if x = 0 then 2 else if x = 1 then -2 else 0

def reply (e : Cell) : Reply :=
  let x : Fin 3 := 0
  let y : Fin 3 := if e.2 = 2 then 2 else 1
  let z : Fin 3 := if e.2 = 2 then 1 else 2
  if e.1 then
    if e.2 = x then ⟨(true,y),(true,z),(false,y),(false,x),(false,z)⟩
    else ⟨(true,z),(true,x),(false,z),(false,x),(false,y)⟩
  else
    if e.2 = x then ⟨(true,x),(true,y),(true,z),(false,y),(false,z)⟩
    else ⟨(true,y),(true,x),(true,z),(false,x),(false,z)⟩

def second (x : Fin 3) : ℤ := if x = 0 then 1 else -1

set_option maxHeartbeats 800000 in
theorem table_one : Table first 2 false (fun _ => 1) cycle := by decide +kernel

set_option maxHeartbeats 800000 in
theorem table_two :
    Table second 1 true (fun i => if i then -1 else 1) reply := by decide +kernel

end Three
end Rows
