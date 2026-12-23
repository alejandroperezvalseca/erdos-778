/- The 32 small boards. The credit list records units, not an array of
   values. No upper bound on the number of spare columns is imposed. -/
import Star.Gap.Rule

namespace Star.Gap

def shape00 : Tile := ⟨3,[0,1,2],[(0,2),(1,2)],false⟩
def shape01 : Tile := ⟨3,[0,0,2],[(0,2),(1,2)],false⟩
def shape02 : Tile := ⟨4,[0,0,1],[(0,1),(2,3)],false⟩
def shape03 : Tile := ⟨3,[0,1,2],[(0,1),(0,2),(1,2)],true⟩
def shape04 : Tile := ⟨4,[0,1,2],[(0,2),(0,3),(1,2)],true⟩
def shape05 : Tile := ⟨4,[0,1,2],[(0,2),(1,2),(2,3)],true⟩
def shape06 : Tile := ⟨5,[0,1,2],[(0,2),(1,2),(3,4)],true⟩
def shape07 : Tile := ⟨3,[0,0,2],[(0,1),(0,2),(1,2)],true⟩
def shape08 : Tile := ⟨4,[0,0,2],[(0,2),(0,3),(1,2)],true⟩
def shape09 : Tile := ⟨4,[0,0,1],[(0,1),(0,2),(2,3)],true⟩
def shape10 : Tile := ⟨5,[0,0,1],[(0,1),(0,4),(2,3)],true⟩
def shape11 : Tile := ⟨2,[0],[],false⟩
def shape12 : Tile := ⟨5,[0,0,1,1,2],[(0,1),(0,2),(1,2),(3,4)],false⟩
def shape13 : Tile := ⟨4,[0,0,1,1,2],[(0,1),(0,2),(1,2),(2,3)],false⟩
def shape14 : Tile := ⟨2,[0],[(0,1)],true⟩
def shape15 : Tile := ⟨3,[0],[(0,2)],true⟩
def shape16 : Tile := ⟨3,[0],[(1,2)],true⟩
def shape17 : Tile := ⟨4,[0,0,1,2,3],[(0,2),(0,3),(1,2),(1,3),(2,3)],true⟩
def shape18 : Tile := ⟨5,[0,0,1,2,3],[(0,2),(0,3),(1,2),(1,3),(2,4)],true⟩
def shape19 : Tile := ⟨4,[0],[(2,3)],true⟩
def shape20 : Tile := ⟨5,[0,0,1,1,2],[(0,1),(0,2),(0,3),(1,2),(3,4)],true⟩
def shape21 : Tile := ⟨6,[0,0,1,1,2],[(0,1),(0,2),(0,5),(1,2),(3,4)],true⟩
def shape22 : Tile := ⟨4,[0,0,1,1,2],[(0,1),(0,2),(0,3),(1,2),(2,3)],true⟩
def shape23 : Tile := ⟨5,[0,0,1,1,2],[(0,1),(0,2),(0,4),(1,2),(2,3)],true⟩
def shape24 : Tile := ⟨5,[0,0,0,1,1,2,3],[(0,1),(0,2),(0,3),(1,2),(1,3),(3,4)],false⟩
def shape25 : Tile := ⟨4,[0,0,0,1,1,2,3],[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],false⟩
def shape26 : Tile := ⟨5,[0,0,1,1,2,3,4],[(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)],true⟩
def shape27 : Tile := ⟨5,[0,0,0,1,1,2,3],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(3,4)],true⟩
def shape28 : Tile := ⟨6,[0,0,0,1,1,2,3],[(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(3,4)],true⟩
def shape29 : Tile := ⟨5,[0,0,0,1,1,2,3],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,3)],true⟩
def shape30 : Tile := ⟨5,[0,0,0,1,1,1,2,3,4],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(3,4)],false⟩
def shape31 : Tile := ⟨6,[0,0,0,1,1,1,2,3,4],[(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(3,4)],true⟩

def atlas : List Tile :=
  [shape00, shape01, shape02, shape03,
   shape04, shape05, shape06, shape07,
   shape08, shape09, shape10, shape11,
   shape12, shape13, shape14, shape15,
   shape16, shape17, shape18, shape19,
   shape20, shape21, shape22, shape23,
   shape24, shape25, shape26, shape27,
   shape28, shape29, shape30, shape31]

theorem small_atlas : ∀ t ∈ atlas, t.Valid ∧ t.es.length < 21 := by
  have b : atlas.all (fun t => t.ok && decide (t.es.length < 21)) = true := by decide +kernel
  intro t ht
  obtain ⟨hok,hle⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp b t ht)
  exact ⟨Tile.valid hok, of_decide_eq_true hle⟩

end Star.Gap
