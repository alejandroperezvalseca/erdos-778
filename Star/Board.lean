/- Degrees and winning conditions, on any finite subset of a vertex type. -/
import Star.Play
import Star.Game
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

open Finset Erdos778
namespace Star
variable {V : Type*} [DecidableEq V]
abbrev Edges (V : Type*) := Finset (Sym2 V)

/-- All edges with two distinct endpoints in H. -/
def board (H : Finset V) : Edges V := H.offDiag.image fun p => s(p.1,p.2)

/-- Degree in a set of cells. An edge to a vertex outside H can serve as
    an extra cell which contributes just one point inside H. -/
def score (A : Edges V) (v : V) : ℕ := (A.filter (v ∈ ·)).card

/-- The defender can use a different witness against each vertex. -/
def Cover (H : Finset V) (A : Edges V) : Prop :=
  ∀ v ∈ H, ∃ w ∈ H, score A v + score A w + 1 ≤ H.card

/-- Conditions guaranteed against the first player's strict winning strategy.
    The second and third inequalities will handle the removed vertex. -/
def Peak (H : Finset V) (A : Edges V) : Prop :=
  A ⊆ board H ∧ ∃ w ∈ H, (∀ v ∈ H, score A v + score A w + 2 ≤ H.card) ∧
    2 * score A w + 3 ≤ H.card ∧ (H.card % 4 ≠ 3 → 2 * score A w + 4 ≤ H.card)

variable {H : Finset V} {A B : Edges V} {x y : V}

@[simp] theorem mem_board : s(x,y) ∈ board H ↔ x ∈ H ∧ y ∈ H ∧ x ≠ y := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp h
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
    change s(a,b) = s(x,y) at e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ha,hb,hne⟩
    · exact ⟨hb,ha,Ne.symm hne⟩
  · intro h
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr h,rfl⟩

theorem board_univ (n : ℕ) : board (univ : Finset (Fin n)) = boardEdges n := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp [boardEdges]

theorem endpoints {e : Sym2 V} (he : e ∈ board H) :
    ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ e = s(x,y) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,hxy⟩ := mem_board.mp he
    exact ⟨x,hx,y,hy,hxy,rfl⟩

theorem score_mono (h : A ⊆ B) (v : V) : score A v ≤ score B v :=
  card_le_card (filter_subset_filter _ h)

theorem score_le_card (A : Edges V) (v : V) : score A v ≤ A.card :=
  card_filter_le _ _

theorem score_union (A B : Edges V) (v : V) :
    score (A ∪ B) v ≤ score A v + score B v := by
  simp only [score,filter_union]
  exact card_union_le _ _

theorem score_add (hd : Disjoint A B) (v : V) :
    score (A ∪ B) v = score A v + score B v := by
  simp only [score,filter_union]
  exact card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))

theorem score_insert (A : Edges V) (e : Sym2 V) (v : V) :
    score (insert e A) v ≤ score A v + 1 := by
  simp only [score, filter_insert]
  split
  · exact card_insert_le _ _
  · omega

@[simp] theorem score_empty (x : V) : score ∅ x = 0 := by simp [score]

theorem score_zero (h : ∀ e ∈ A, x ∉ e) : score A x = 0 := by
  rw [score,card_eq_zero,filter_eq_empty_iff]
  exact h

theorem score_out (sub : A ⊆ board H) (hx : x ∉ H) : score A x = 0 := by
  apply score_zero
  intro e he hx'
  obtain ⟨a,ha,b,hb,_,rfl⟩ := endpoints (sub he)
  rcases Sym2.mem_iff.mp hx' with rfl | rfl <;> contradiction

theorem score_insert_of_notMem {e : Sym2 V} (h : x ∉ e) :
    score (insert e A) x = score A x := by simp [score,filter_insert,h]

theorem cover_down (h : A ⊆ B) (hc : Cover H B) : Cover H A := by
  intro v hv
  obtain ⟨w,hw,hvw⟩ := hc v hv
  exact ⟨w,hw,by have := score_mono h v; have := score_mono h w; omega⟩

section graph
open scoped Classical
variable {n : ℕ} {S T : Edges (Fin n)}

theorem edge_graphOf (h : S ⊆ boardEdges n) : (graphOf S).edgeFinset = S := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,graphOf,
      SimpleGraph.fromEdgeSet_adj]
    simp only [mem_coe,and_iff_left_iff_imp]
    intro he
    have := h he
    rw [← board_univ] at this
    exact (mem_board.mp this).2.2

theorem score_graphOf (h : S ⊆ boardEdges n) (x : Fin n) :
    score S x = (graphOf S).degree x := by
  let G := graphOf S
  have he : G.incidenceFinset x = S.filter (x ∈ ·) := by
    ext e
    rw [SimpleGraph.mem_incidenceFinset,mem_filter]
    change e ∈ G.edgeSet ∧ x ∈ e ↔ _
    rw [← SimpleGraph.mem_edgeFinset,show G.edgeFinset = S from edge_graphOf h]
  rw [score,← he]
  exact G.card_incidenceFinset_eq_degree x

theorem score_full (x : Fin n) : score (boardEdges n) x + 1 = n := by
  let G : SimpleGraph (Fin n) := ⊤
  have he : G.incidenceFinset x = (boardEdges n).filter (x ∈ ·) := by
    ext e
    rw [SimpleGraph.mem_incidenceFinset,mem_filter]
    change e ∈ G.edgeSet ∧ x ∈ e ↔ e ∈ G.edgeFinset ∧ x ∈ e
    rw [SimpleGraph.mem_edgeFinset]
  rw [score,← he,G.card_incidenceFinset_eq_degree]
  have h : G.degree x = n - 1 := by simp [G]
  have := x.isLt
  omega

theorem score_partition (he : S ∪ T = boardEdges n) (hd : Disjoint S T) (x : Fin n) :
    score S x + score T x + 1 = n := by
  rw [← score_add hd,he,score_full]

theorem sum_score (hs : S ⊆ boardEdges n) : ∑ x, score S x = 2 * S.card := by
  simp_rw [score_graphOf hs]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  apply congrArg (fun a : Edges (Fin n) => 2 * a.card)
  ext e
  simpa only [SimpleGraph.mem_edgeFinset] using Finset.ext_iff.mp (edge_graphOf hs) e

end graph
end Star
