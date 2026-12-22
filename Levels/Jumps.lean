/- Counting exceptional sizes by the increments of the guaranteed degree. -/
import Levels.Early
import Mathlib.Data.Finset.Prod

open Finset
open scoped Classical
noncomputable section
namespace Levels

/-- Index i stands for board size i+1. -/
def jumps (N : ℕ) := (range N).filter (fun i => b (i+1) + 2 ≤ b (i+3))
def earlySizes (t N : ℕ) := (range N).filter (fun i => Early t (i+1))

theorem jumps_count (N : ℕ) : (jumps N).card + N ≤ b (N+1) + b (N+2) := by
  induction N with
  | zero => simp [jumps]
  | succ N ih =>
    have h : b (N+1)+1 ≤ b (N+3) := grows (m:=N+1) (by omega)
    change (jumps (N+1)).card + (N+1) ≤ b (N+2)+b (N+3)
    rw [jumps, range_add_one, filter_insert]
    by_cases hw : b (N+1)+2 ≤ b (N+3)
    · rw [ite_eq_left hw]
      have h' := card_insert_le N (jumps N)
      unfold jumps at ih h'
      omega
    · rw [ite_eq_right hw]
      unfold jumps at ih
      omega

private theorem recent {i t : ℕ} (h : 2*t ≤ i)
    (hj : b (i+1-2*t)+t+2 ≤ b (i+3)) :
    ∃ j d, j + 2*d = i ∧ d ≤ t ∧ b (j+1)+2 ≤ b (j+3) := by
  induction t generalizing i with
  | zero => exact ⟨i,0,by omega,by omega,by simpa using hj⟩
  | succ t ih =>
    by_cases a : b (i+1)+2 ≤ b (i+3)
    · exact ⟨i,0,by omega,by omega,a⟩
    have eq : i-2+1-2*t = i+1-2*(t+1) := by omega
    have eq' : i-2+3 = i+1 := by omega
    obtain ⟨j,d,hj,hd,good⟩ := ih (i:=i-2) (by omega) (by rw [eq,eq']; omega)
    exact ⟨j,d+1,by omega,by omega,good⟩

theorem early_count (t N : ℕ) :
    (earlySizes t N).card ≤ 2*t + (t+1)*(jumps N).card := by
  let S := (range (t+1) ×ˢ jumps N).image (fun p => p.2+2*p.1)
  have ss : earlySizes t N ⊆ range (2*t) ∪ S := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have hN := mem_range.mp hi
    rcases lt_or_ge i (2*t) with hl | hl
    · exact mem_union_left _ (mem_range.mpr hl)
    obtain ⟨j,d,he,hd,good⟩ := recent hl (jump (by omega) h)
    apply mem_union_right
    apply mem_image.mpr
    exact ⟨(d,j),mem_product.mpr ⟨mem_range.mpr (by simp; omega),
      mem_filter.mpr ⟨mem_range.mpr (by omega),good⟩⟩,he⟩
  apply (card_le_card ss).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  apply Nat.add_le_add_left
  apply card_image_le.trans
  rw [card_product,card_range]

end Levels
