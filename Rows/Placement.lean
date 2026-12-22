/- From the two labelled rows and their columns to the ordinary edges. -/
import Rows.Endgame
import Star.Spokes

open Finset Star Erdos778
namespace Rows
variable {V : Type*} [DecidableEq V] {m : ℕ}

structure Frame (V : Type*) (m : ℕ) where
  row : Bool → V
  col : Fin m → V
  rows : Function.Injective row
  cols : Function.Injective col
  apart : ∀ i x, row i ≠ col x

namespace Frame
variable (F : Frame V m)

def inside : Finset V := univ.image F.col
def all : Finset V := insert (F.row true) (insert (F.row false) F.inside)
def opening : Sym2 V := s(F.row true,F.row false)
def cell (a : Bool × Fin m) : Sym2 V := s(F.row a.1,F.col a.2)

omit [DecidableEq V] in
theorem distinct : F.row true ≠ F.row false := F.rows.ne (by decide)

omit [DecidableEq V] in
theorem cells : Function.Injective F.cell := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  change s(F.row i,F.col x) = s(F.row j,F.col y) at he
  rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,_⟩
  · exact Prod.ext (F.rows a) (F.cols b)
  · exact (F.apart _ _ a).elim

theorem col_in (x : Fin m) : F.col x ∈ F.inside := mem_image_of_mem _ (mem_univ _)

theorem row_out (i : Bool) : F.row i ∉ F.inside := by
  intro h
  obtain ⟨x,_,e⟩ := mem_image.mp h
  exact F.apart i x e.symm

theorem outside (a : Bool × Fin m) : F.cell a ∉ board F.inside := by
  intro h
  exact F.row_out _ (mem_board.mp h).1

theorem size : F.all.card = m + 2 := by
  have hn : F.row true ∉ insert (F.row false) F.inside := by simp [F.distinct,F.row_out]
  rw [all,card_insert_of_notMem hn,card_insert_of_notMem (F.row_out _),
    inside,card_image_of_injective _ F.cols,card_univ,Fintype.card_fin]

theorem copy : (boardEdges m).image (Sym2.map F.col) = board F.inside := by
  rw [← board_univ]
  exact image_board F.cols (fun x _ => F.col_in x) (fun _ hx => mem_image.mp hx)

theorem remaining : (board F.all).erase F.opening =
    board F.inside ∪ (grid univ).image F.cell := by
  have he : (grid univ).image F.cell = strip (F.row true) (F.row false) F.inside := by
    ext e
    constructor
    · intro h
      obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp h
      apply pair_strip.mpr
      exact Or.inl ⟨by cases i <;> simp,F.col_in x⟩
    · intro h
      obtain ⟨a,ha,y,hy,rfl⟩ := strip_ends h
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      rcases ha with rfl|rfl
      · exact mem_image.mpr ⟨(true,x),by simp,rfl⟩
      · exact mem_image.mpr ⟨(false,x),by simp,rfl⟩
  rw [he,all,board_two F.distinct (F.row_out _) (F.row_out _),opening,erase_insert]
  simp [F.row_out]

theorem score_row (A : Marks (Fin m)) (i : Bool) :
    score (A.image F.cell) (F.row i) = #(A.filter (·.1 = i)) := by
  simp only [score,filter_image,card_image_of_injective _ F.cells]
  congr 1
  ext a
  simp [cell,Sym2.mem_iff,F.apart,F.rows.eq_iff,eq_comm]

theorem score_col (A : Marks (Fin m)) (x : Fin m) :
    score (A.image F.cell) (F.col x) = #(A.filter (·.2 = x)) := by
  simp only [score,filter_image,card_image_of_injective _ F.cells]
  congr 1
  ext a
  simp [cell,Sym2.mem_iff,F.apart,F.cols.eq_iff,eq_comm]

/-- The witness in the endgame is valid in the full complete graph. -/
theorem covers {R : Edges (Fin m)} {A : Marks (Fin m)} (hs : R ⊆ boardEdges m)
    (hc : Clears (bias R) A) :
    Cover F.all (insert F.opening (R.image (Sym2.map F.col) ∪ A.image F.cell)) := by
  let S := R.image (Sym2.map F.col)
  let T := A.image F.cell
  let D := insert F.opening (S ∪ T)
  have ss : S ⊆ board F.inside := by rw [← F.copy]; exact image_mono _ hs
  have internal (x : Fin m) :
      2 * (score D (F.col x) : ℤ) ≤ m + 1 + level (bias R) A x := by
    have hn : F.col x ∉ F.opening := by
      exact fun he => (Sym2.mem_iff.mp he).elim
        (fun h => F.apart true x h.symm) (fun h => F.apart false x h.symm)
    have h := score_union S T (F.col x)
    unfold D
    rw [score_insert_of_notMem hn]
    unfold S T at h
    rw [image_score F.cols,score_col] at h
    unfold S T level bias
    omega
  have outer (i : Bool) : 2 * (score D (F.row i) : ℤ) ≤ m + 1 + (1 + shift univ A i) := by
    have h := score_union S T (F.row i)
    rw [score_out ss (F.row_out i)] at h
    have hi := score_insert (S ∪ T) F.opening (F.row i)
    have he : score T (F.row i) = _ := F.score_row A i
    unfold D shift
    rw [card_univ,Fintype.card_fin]
    omega
  change Cover F.all D
  intro v hv
  have member (x : Fin m) : F.col x ∈ F.all :=
    mem_insert_of_mem (mem_insert_of_mem (F.col_in x))
  have row_case (i : Bool) : ∃ w ∈ F.all, score D (F.row i) + score D w + 1 ≤ F.all.card := by
    obtain ⟨y,hy⟩ := hc.2 i
    exact ⟨F.col y,member y,by have := internal y; have := outer i; rw [F.size]; omega⟩
  rcases mem_insert.mp hv with rfl|hv
  · exact row_case true
  rcases mem_insert.mp hv with rfl|hv
  · exact row_case false
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy⟩ := hc.1 x
  exact ⟨F.col y,member y,by have := internal x; have := internal y; rw [F.size]; omega⟩

end Frame
end Rows
