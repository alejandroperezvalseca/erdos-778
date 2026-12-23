/- Complete inverse-move certificates, in the order of Tile.options.
   Each row first treats the bare board and then exposes two columns.
   The kernel checks the moves, resulting scores and all identifications. -/
import Star.Gap.Atlas

namespace Star.Gap

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private def row00a : List Answer :=
  [.keep 3 0 [0,1,2,3,4],
   .keep 4 0 [0,1,2,3,4],
   .keep 4 0 [0,1,2,4,3],
   .keep 4 0 [1,0,2,3,4],
   .keep 4 0 [1,0,2,4,3],
   .keep 5 0 [0,1,2,3,4],
   .keep 5 0 [0,1,2,4,3],
   .keep 6 0 [0,1,2,3,4]]

private def row00b : List Answer :=
  [.keep 3 1 [0,1,2,3,4,5,6],
   .keep 4 1 [0,1,2,5,3,4,6],
   .keep 4 1 [0,1,2,6,3,4,5],
   .keep 4 1 [1,0,2,5,3,4,6],
   .keep 4 1 [1,0,2,6,3,4,5],
   .keep 26 0 [0,1,2,3,4,5,6],
   .keep 26 0 [0,1,2,4,3,5,6],
   .keep 5 1 [0,1,2,5,3,4,6],
   .keep 5 1 [0,1,2,6,3,4,5],
   .keep 26 0 [0,1,3,4,2,5,6],
   .keep 5 1 [0,1,3,5,2,4,6],
   .keep 5 1 [0,1,3,6,2,4,5],
   .keep 5 1 [0,1,4,5,2,3,6],
   .keep 5 1 [0,1,4,6,2,3,5],
   .keep 6 1 [0,1,2,5,6,3,4]]

theorem covers00 : Covered atlas shape00 :=
  ⟨⟨row00a, by decide +kernel⟩, ⟨row00b, by decide +kernel⟩⟩

private def row01a : List Answer :=
  [.keep 7 0 [0,1,2,3,4],
   .keep 8 0 [0,1,2,3,4],
   .keep 8 0 [0,1,2,4,3],
   .stop (Plan.fixed [(0,2),(1,3),(1,2)]),
   .stop (Plan.fixed [(0,2),(1,4),(1,2)]),
   .stop (Plan.fixed [(0,2),(2,3),(1,2)]),
   .stop (Plan.fixed [(0,2),(2,4),(1,2)]),
   .stop (Plan.fixed [(0,2),(3,4),(1,2)])]

private def row01b : List Answer :=
  [.keep 7 1 [0,1,2,3,4,5,6],
   .keep 8 1 [0,1,2,5,3,4,6],
   .keep 8 1 [0,1,2,6,3,4,5],
   .stop (Plan.fixed [(0,3),(1,5),(1,3),(0,4),(0,2),(1,4),(1,2)]),
   .stop (Plan.fixed [(0,3),(1,6),(1,3),(0,4),(0,2),(1,4),(1,2)]),
   .stop (Plan.fixed [(0,3),(2,3),(1,2),(1,3),(1,4),(0,4),(0,2)]),
   .stop (Plan.fixed [(0,4),(2,4),(1,2),(0,3),(0,2),(1,3),(1,4)]),
   .stop (Plan.fixed [(0,3),(2,5),(1,2),(1,3),(1,4),(0,4),(0,2)]),
   .stop (Plan.fixed [(0,3),(2,6),(1,2),(1,3),(1,4),(0,4),(0,2)]),
   .stop (Plan.fixed [(0,3),(3,4),(1,4),(1,3),(1,2),(0,4),(0,2)]),
   .stop (Plan.fixed [(0,3),(3,5),(1,3),(0,4),(0,2),(1,4),(1,2)]),
   .stop (Plan.fixed [(0,3),(3,6),(1,3),(0,4),(0,2),(1,4),(1,2)]),
   .stop (Plan.fixed [(0,3),(4,5),(1,4),(1,3),(1,2),(0,4),(0,2)]),
   .stop (Plan.fixed [(0,3),(4,6),(1,4),(1,3),(1,2),(0,4),(0,2)]),
   .stop (Plan.fixed [(0,3),(5,6),(1,3),(0,4),(0,2),(1,4),(1,2)])]

theorem covers01 : Covered atlas shape01 :=
  ⟨⟨row01a, by decide +kernel⟩, ⟨row01b, by decide +kernel⟩⟩

private def row02a : List Answer :=
  [.keep 9 0 [0,1,2,3,4,5],
   .keep 9 0 [0,1,3,2,4,5],
   .keep 10 0 [0,1,2,3,4,5],
   .keep 10 0 [0,1,2,3,5,4],
   .stop (Plan.fixed [(0,1),(1,2),(2,3)]),
   .stop (Plan.fixed [(0,1),(1,3),(2,3)]),
   .stop (Plan.fixed [(0,1),(1,4),(2,3)]),
   .stop (Plan.fixed [(0,1),(1,5),(2,3)]),
   .stop (Plan.fixed [(0,1),(2,4),(2,3)]),
   .stop (Plan.fixed [(0,1),(2,5),(2,3)]),
   .stop (Plan.fixed [(0,1),(3,4),(2,3)]),
   .stop (Plan.fixed [(0,1),(3,5),(2,3)]),
   .stop (Plan.fixed [(0,1),(4,5),(2,3)])]

private def row02b : List Answer :=
  [.keep 9 1 [0,1,2,3,4,5,6,7],
   .keep 9 1 [0,1,3,2,4,5,6,7],
   .keep 10 1 [0,1,2,3,6,4,5,7],
   .keep 10 1 [0,1,2,3,7,4,5,6],
   .stop (Plan.fixed [(0,4),(1,2),(2,3),(1,4),(1,5),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,4),(1,3),(2,3),(1,4),(1,5),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,4),(1,6),(1,4),(0,5),(0,1),(1,5),(2,3)]),
   .stop (Plan.fixed [(0,4),(1,7),(1,4),(0,5),(0,1),(1,5),(2,3)]),
   .stop (Plan.fixed [(0,4),(2,4),(2,3),(1,4),(1,5),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,5),(2,5),(2,3),(0,4),(0,1),(1,4),(1,5)]),
   .stop (Plan.fixed [(0,4),(2,6),(2,3),(1,4),(1,5),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,4),(2,7),(2,3),(1,4),(1,5),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,4),(3,4),(2,3),(1,4),(1,5),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,5),(3,5),(2,3),(0,4),(0,1),(1,4),(1,5)]),
   .stop (Plan.fixed [(0,4),(3,6),(2,3),(1,4),(1,5),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,4),(3,7),(2,3),(1,4),(1,5),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,4),(4,5),(1,5),(1,4),(2,3),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,4),(4,6),(1,4),(0,5),(0,1),(1,5),(2,3)]),
   .stop (Plan.fixed [(0,4),(4,7),(1,4),(0,5),(0,1),(1,5),(2,3)]),
   .stop (Plan.fixed [(0,4),(5,6),(1,5),(1,4),(2,3),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,4),(5,7),(1,5),(1,4),(2,3),(0,5),(0,1)]),
   .stop (Plan.fixed [(0,4),(6,7),(1,4),(0,5),(0,1),(1,5),(2,3)])]

theorem covers02 : Covered atlas shape02 :=
  ⟨⟨row02a, by decide +kernel⟩, ⟨row02b, by decide +kernel⟩⟩

private def row03a : List Answer :=
  [.stop (Plan.fixed [(1,2),(0,1),(0,2),(0,3)]),
   .stop (Plan.fixed [(1,2),(0,1),(0,2),(0,4)]),
   .stop (Plan.fixed [(0,2),(0,1),(1,2),(1,3)]),
   .stop (Plan.fixed [(0,2),(0,1),(1,2),(1,4)]),
   .stop (Plan.fixed [(0,1),(0,2),(1,2),(2,3)]),
   .stop (Plan.fixed [(0,1),(0,2),(1,2),(2,4)]),
   .stop (Plan.fixed [(0,1),(0,2),(1,2),(3,4)])]

private def row03b : List Answer :=
  [.stop (Plan.fixed [(0,3),(1,3),(1,4),(0,4),(1,2),(0,1),(0,2),(0,5)]),
   .stop (Plan.fixed [(0,3),(1,3),(1,4),(0,4),(1,2),(0,1),(0,2),(0,6)]),
   .stop (Plan.fixed [(0,3),(1,3),(1,4),(0,4),(0,2),(0,1),(1,2),(1,5)]),
   .stop (Plan.fixed [(0,3),(1,3),(1,4),(0,4),(0,2),(0,1),(1,2),(1,6)]),
   .stop (Plan.fixed [(0,3),(2,3),(1,2),(1,3),(0,4),(1,4),(0,1),(0,2)]),
   .stop (Plan.fixed [(0,3),(1,3),(0,1),(0,4),(1,4),(0,2),(1,2),(2,4)]),
   .stop (Plan.fixed [(0,3),(1,3),(0,4),(1,4),(0,1),(0,2),(1,2),(2,5)]),
   .stop (Plan.fixed [(0,3),(1,3),(0,4),(1,4),(0,1),(0,2),(1,2),(2,6)]),
   .stop (Plan.fixed [(0,3),(3,4),(1,4),(1,3),(0,2),(0,1),(1,2),(0,4)]),
   .stop (Plan.fixed [(0,3),(1,3),(0,4),(1,4),(0,2),(0,1),(1,2),(3,5)]),
   .stop (Plan.fixed [(0,3),(1,3),(0,4),(1,4),(0,2),(0,1),(1,2),(3,6)]),
   .stop (Plan.fixed [(0,3),(1,3),(0,1),(0,4),(1,4),(0,2),(1,2),(4,5)]),
   .stop (Plan.fixed [(0,3),(1,3),(0,1),(0,4),(1,4),(0,2),(1,2),(4,6)]),
   .stop (Plan.fixed [(0,3),(1,3),(0,4),(1,4),(0,1),(0,2),(1,2),(5,6)])]

theorem covers03 : Covered atlas shape03 :=
  ⟨⟨row03a, by decide +kernel⟩, ⟨row03b, by decide +kernel⟩⟩

end Star.Gap
