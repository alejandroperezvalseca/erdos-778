/- The exceptional table on five vertices. -/
import Fixed.Table

open Finset
namespace Fixed

def leftFive (k : Fin 5) : Sub 5 :=
  match k with
  | 0 => {0,1}
  | 1 => {0,3}
  | 2 => {0,4}
  | 3 => {1,2}
  | 4 => {1,3}

def rightFive (k : Fin 5) : Sub 5 :=
  match k with
  | 0 => {0,2}
  | 1 => {2,3}
  | 2 => {3,4}
  | 3 => {2,4}
  | 4 => {1,4}

def five : Table 5 5 where
  l := leftFive
  r := rightFive
  sizeL := by decide +kernel
  sizeR := by decide +kernel
  blanks := by decide +kernel
  covers := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem five_wins : five.Wins := by
  unfold Table.Wins
  decide +kernel

end Fixed
