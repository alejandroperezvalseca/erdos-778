import Fixed.Five
import Fixed.Small

namespace Fixed

/-- Among complete graphs with at least two vertices, only K₅ has a fixed
pairing such that every transversal gives Bob at least a draw. -/
theorem classification {n : ℕ} (h : 2 ≤ n) : HasPairing n ↔ n = 5 := by
  constructor
  · rintro ⟨_,_,w⟩
    exact Table.only_five h w
  · rintro rfl
    exact ⟨5,five,five_wins⟩

end Fixed
