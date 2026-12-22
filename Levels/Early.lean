/- Strategies choosing a separating degree before Alice has touched many vertices. -/
import Levels.Outside

open Finset Erdos778
namespace Levels
open Star
variable {n t : ℕ} {R U : Edges (Fin n)} {turn : Bool}

/-- In a final colouring Red has degree at least k somewhere and
Blue has degree less than k everywhere. -/
def separates (k : ℕ) (red : Edges (Fin n)) : Prop :=
  (∃ x, k ≤ score red x) ∧ (∀ x, n ≤ score red x + k)

/-- Alice may name a score k after any history in her strategy, while her edges
use at most 2t vertices. The choice can depend on that history. Until she names
the score she must keep playing. The turn flag is true for Bob. -/
inductive Choose (n t : ℕ) : Edges (Fin n) → Edges (Fin n) → Bool → Prop
  | settle {U R : Edges (Fin n)} {turn : Bool} {k : ℕ} {D : Finset (Fin n)} : D.card ≤ 2*t → R ⊆ board D →
      Play false U turn (fun B => separates k (R ∪ (U \ B))) → Choose n t U R turn
  | red {U R : Edges (Fin n)} {e : Sym2 (Fin n)} : e ∈ U → Choose n t (U.erase e) (insert e R) true → Choose n t U R false
  | blue {U R : Edges (Fin n)} : U.Nonempty → (∀ e ∈ U, Choose n t (U.erase e) R false) →
      Choose n t U R true

def Early (t n : ℕ) := Choose n t (boardEdges n) ∅ false

private theorem diff_eq {V : Type*} [DecidableEq V] {A B C : Finset V}
    (h : A ∪ B = C) (d : Disjoint A B) : C \ A = B := by
  rw [←h]
  ext x
  simp only [mem_sdiff,mem_union]
  have no : x ∈ A → x ∉ B := fun h => disjoint_left.mp d h
  grind

/-- Use a common objective in all branches of the adaptive strategy. -/
theorem follow {P : Edges (Fin n) → Prop} (h : Choose n t U R turn) (hs : U ⊆ boardEdges n)
    (works : ∀ {U R : Edges (Fin n)} {turn : Bool} {k : ℕ} {D : Finset (Fin n)},
      U ⊆ boardEdges n → D.card ≤ 2*t → R ⊆ board D →
      Play false U turn (fun B => separates k (R ∪ (U \ B))) →
      Play false U turn (fun B => P (R ∪ (U \ B)))) :
    Play false U turn (fun B => P (R ∪ (U \ B))) := by
  induction h with
  | @settle U R turn k D hD hr h =>
    exact works hs hD hr h
  | @red U R e he _ ih =>
    apply Play.take he
    apply (ih ((erase_subset _ _).trans hs)).weaken
    rintro B hb hx
    have no : e ∉ B := fun h => notMem_erase _ _ (hb h)
    have eq : insert e R ∪ (U.erase e \ B) = R ∪ (U \ B) := by
      ext z
      simp only [mem_insert,mem_sdiff,mem_union,mem_erase]
      grind
    rwa [eq] at hx
  | @blue U R ne _ ih =>
    apply Play.attack ne
    intro e he
    apply (ih e he ((erase_subset _ _).trans hs)).weaken
    rintro B _ hx
    have eq : U.erase e \ B = U \ insert e B := by
      ext z
      simp only [mem_sdiff,mem_erase,mem_insert]
      grind
    rwa [eq] at hx

/-- After an early choice, Bob can still secure the uniform floor on the
vertices Alice has avoided. Thus the chosen k must exceed that floor. -/
theorem convert (hn : 2*t < n) (h : Choose n t U R turn) (hs : U ⊆ boardEdges n) :
    Play false U turn (fun B => ∃ x, b (n-2*t)+t+1 ≤ score (R ∪ (U \ B)) x) := by
  apply follow (P:=fun R => ∃ x, b (n-2*t)+t+1 ≤ score R x) h hs
  intro U R turn k D hs hD hr h
  have w := avoid (turn:=!turn) hn hs hr hD
  obtain ⟨B,A,he,hd,⟨_,small⟩,x,_,large⟩ := h.duel w (by cases turn <;> decide)
  have h₁ := small x
  rw [diff_eq he hd] at h₁
  dsimp only at large
  have hk : b (n-2*t)+t+1 ≤ k := by omega
  apply h.weaken
  rintro B' _ ⟨⟨y,hy⟩,_⟩
  exact ⟨y,hk.trans hy⟩

theorem jump (hn : 2*t < n) (h : Early t n) : b (n-2*t)+t+2 ≤ b (n+2) := by
  apply step (k:=b (n-2*t)+t+1)
  apply (convert hn h (Subset.refl _)).weaken
  rintro B hb ⟨x,hx⟩
  have hp := score_partition (union_sdiff_of_subset hb) (Disjoint.symm sdiff_disjoint) x
  rw [empty_union] at hx
  exact ⟨x,mem_univ _,by omega⟩

end Levels
