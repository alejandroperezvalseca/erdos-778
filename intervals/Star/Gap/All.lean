/- Assembly of the finite certificate. -/
import Star.Gap.Rows0
import Star.Gap.Rows1
import Star.Gap.Rows2
import Star.Gap.Rows3
import Star.Gap.Rows4
import Star.Gap.Rows5
import Star.Gap.Rows6
import Star.Gap.Rows7
import Star.Gap.Full

namespace Star.Gap

theorem covers_atlas : ∀ t ∈ atlas, Covered atlas t := by
  intro t ht
  simp only [atlas,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covers00
  · exact covers01
  · exact covers02
  · exact covers03
  · exact covers04
  · exact covers05
  · exact covers06
  · exact covers07
  · exact covers08
  · exact covers09
  · exact covers10
  · exact covers11
  · exact covers12
  · exact covers13
  · exact covers14
  · exact covers15
  · exact covers16
  · exact covers17
  · exact covers18
  · exact covers19
  · exact covers20
  · exact covers21
  · exact covers22
  · exact covers23
  · exact covers24
  · exact covers25
  · exact covers26
  · exact covers27
  · exact covers28
  · exact covers29
  · exact covers30
  · exact covers31

theorem begins_atlas : UnitStart atlas := by
  apply unit_start
  change shape11 ∈ atlas
  simp only [atlas,List.mem_cons]
  tauto

/-- On a complete board of order 4k+3, k positive, a strict win can
    always be achieved with maximum degree at least (n+3)/2. -/
theorem strong {H : Finset ℕ} (hn : 7 ≤ H.card) (hm : H.card % 4 = 3)
    (h : Play false (board H) false (Peak H)) : Play false (board H) false (Raised H) :=
  raise_peak begins_atlas covers_atlas small_atlas hn hm h

end Star.Gap
