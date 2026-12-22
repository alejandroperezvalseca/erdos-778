/- Erdős 778(iii), defence on the two rows of the opening edge.
For all n ≥ 5, Red has to intervene at least twice while the interior
is still nonempty. These interventions need not be consecutive. -/
import Rows.Placement

open Finset Star Erdos778
namespace Rows
variable {V : Type*} [DecidableEq V] {m : ℕ}

theorem Frame.defence (F : Frame V m) (hm : 3 ≤ m) :
    Defence (board F.inside) 1 ((board F.all).erase F.opening) false
      (fun S => Cover F.all (insert F.opening S)) := by
  let P (T : Edges V) := ∃ R ⊆ boardEdges m, Good (bias R) ∧ R.image (Sym2.map F.col) = T
  have move : Play false (board F.inside) false P := by
    rw [← F.copy]
    exact Play.rename (lift_edges F.cols) (start_good (by omega : 2 ≤ m))
      (fun R hs hg => ⟨R,hs,hg,rfl⟩)
  rw [F.remaining]
  apply interleave F.cells F.outside (Subset.refl _) move
  rintro T _ ⟨R,hs,hg,rfl⟩ hc
  have hcard : (board F.inside).card = (boardEdges m).card := by
    rw [← F.copy,card_image_of_injective _ (lift_edges F.cols)]
  rw [hcard,card_image_of_injective _ (lift_edges F.cols)] at hc
  obtain ⟨b,hb⟩ := profile hm hs (by simpa using hc) hg
  rw [hcard]
  apply endgames hb F.cells
  · intro A B sub
    apply cover_down
    exact insert_subset_insert _ (union_subset_union (Subset.refl _) sub)
  · exact fun A ha => F.covers hs ha

/-- The subgraph after deleting both endpoints of the opening. -/
def interior (H : Finset V) (u v : V) := (H.erase u).erase v

theorem on_board (H : Finset V) (hc : H.card = m + 2) (hm : 3 ≤ m)
    (u v : V) (hu : u ∈ H) (hv : v ∈ H) (hne : u ≠ v) :
    Defence (board (interior H u v)) 1 ((board H).erase s(u,v)) false
      (fun S => Cover H (insert s(u,v) S)) := by
  let J := interior H u v
  have hJ : J.card = m := by
    have := rest_count hu hv hne
    change (rest H u v).card = m
    omega
  let e : Fin m ≃ J := Fintype.equivOfCardEq (by simp [hJ])
  let F : Frame V m := {
    row := fun i => if i then u else v
    col := fun x => e x
    rows := by intro i j; cases i <;> cases j <;> simp [hne,hne.symm]
    cols := fun _ _ h => e.injective (Subtype.ext h)
    apart := by
      intro i x
      have hh := (e x).property
      change (e x).val ∈ (H.erase u).erase v at hh
      simp only [mem_erase] at hh
      cases i
      · exact hh.1.symm
      · exact hh.2.1.symm }
  have inside : F.inside = J := by
    ext x
    constructor
    · intro h
      obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact (e y).property
    · intro h
      exact mem_image.mpr ⟨e.symm ⟨x,h⟩,mem_univ _,by simp [F]⟩
  have all : F.all = H := by
    rw [Frame.all,inside]
    change insert u (insert v ((H.erase u).erase v)) = H
    rw [insert_erase (mem_erase.mpr ⟨hne.symm,hv⟩),insert_erase hu]
  have answer := F.defence hm
  rw [inside,all] at answer
  exact answer

/-- The two-row theorem on the actual board of Erdős 778(iii).
After Red opens uv, Blue is to move. The predicate Defence counts only
red moves not in the indicated internal graph while it remains nonempty. -/
theorem two_rows {n : ℕ} (hn : 5 ≤ n) (u v : Fin n) (hne : u ≠ v) :
    Defence (board (interior univ u v)) 1 ((boardEdges n).erase s(u,v)) false
      (fun S => Cover univ (insert s(u,v) S)) := by
  rw [← board_univ]
  exact on_board univ (m:=n-2) (by rw [card_univ,Fintype.card_fin]; omega)
    (by omega) u v (mem_univ _) (mem_univ _) hne

theorem Defence.weaken {E : Type*} [DecidableEq E] {I U : Finset E} {t : Bool} {k : ℕ}
    {P Q : Finset E → Prop} (d : Defence I k U t P)
    (imp : ∀ A ⊆ U, P A → Q A) : Defence I k U t Q := by
  induction d generalizing Q with
  | finish h => exact .finish (h.weaken imp)
  | blue he _ ih => exact .blue he (ih (fun a ha => imp a (ha.trans (erase_subset _ _))))
  | red ne _ _ h₁ h₂ =>
    apply Defence.red ne
    · intro e he hi
      apply h₁ e he hi
      exact fun a ha => imp _ (insert_subset_iff.mpr ⟨he,ha.trans (erase_subset _ _)⟩)
    · intro e he hi hk
      apply h₂ e he hi hk
      exact fun a ha => imp _ (insert_subset_iff.mpr ⟨he,ha.trans (erase_subset _ _)⟩)

open scoped Classical in
/-- The two-row conclusion in terms of actual graph maximum degrees.
S consists of Red's moves after the opening, hence Blue gets the complement. -/
theorem max_degree {n : ℕ} (hn : 5 ≤ n) (u v : Fin n) (hne : u ≠ v) :
    Defence (board (interior univ u v)) 1 ((boardEdges n).erase s(u,v)) false
      (fun S => let R := insert s(u,v) S
                (graphOf R).maxDegree ≤ (graphOf (boardEdges n \ R)).maxDegree) := by
  apply (two_rows hn u v hne).weaken
  intro S hs cover
  let R := insert s(u,v) S
  let B := boardEdges n \ R
  have sub : R ⊆ boardEdges n := by
    exact insert_subset_iff.mpr ⟨by rw [← board_univ]; simp [hne],hs.trans (erase_subset _ _)⟩
  have sub' : B ⊆ boardEdges n := sdiff_subset
  have eq : R ∪ B = boardEdges n := union_sdiff_of_subset sub
  have disj : Disjoint R B := disjoint_left.mpr fun _ hr hb => (mem_sdiff.mp hb).2 hr
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨x,hx⟩ := (graphOf R).exists_maximal_degree_vertex
  obtain ⟨y,_,hy⟩ := cover x (mem_univ _)
  rw [card_univ,Fintype.card_fin] at hy
  have hp := score_partition eq disj y
  have hb := (graphOf B).degree_le_maxDegree y
  rw [← score_graphOf sub' y] at hb
  change (graphOf R).maxDegree ≤ (graphOf B).maxDegree
  rw [hx,← score_graphOf sub x]
  change score R x + score R y + 1 ≤ n at hy
  omega

end Rows
