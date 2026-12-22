/- Connecting the one-cell game to the definitions of Formal Conjectures. -/
import Star.Board

open Finset Erdos778
open scoped Classical
namespace Star
variable {n : ℕ} {R B : Edges (Fin n)}

/-- In a strict win, the losing side's minimum degree is far enough below half
    to cover one extra vertex. For the stronger bound only 3 mod 4 is exceptional. -/
private theorem low_degree (hn : 3 ≤ n) (he : R ∪ B = boardEdges n)
    (hd : Disjoint R B) (count : R.card = B.card ∨ R.card = B.card + 1)
    (w : Fin n) (h : ∀ v, score B v + score B w + 2 ≤ n) :
    2 * score B w + 3 ≤ n ∧ (n % 4 ≠ 3 → 2 * score B w + 4 ≤ n) := by
  have hb : B ⊆ boardEdges n := he ▸ subset_union_right
  have total : n * (n - 1) / 2 = R.card + B.card := by
    rw [← Nat.choose_two_right, ← card_boardEdges, ← he, card_union_of_disjoint hd]
  have sum := sum_score hb
  have self := h w
  have h₁ : 2 * score B w + 3 ≤ n := by
    by_contra! hbad
    have eq : n = 2 * score B w + 2 := by omega
    have hle : ∑ v, score B v ≤ ∑ _v : Fin n, score B w :=
      Finset.sum_le_sum fun v _ => by have := h v; omega
    rw [sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hn' : n - 1 = 2 * score B w + 1 := by omega
    rw [hn',Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm n 2,
      Nat.mul_assoc] at total
    omega
  refine ⟨h₁, fun hm => ?_⟩
  by_contra! hbad
  have eq : n = 2 * score B w + 3 := by omega
  have hlt : ∑ v, score B v < ∑ _v : Fin n, (score B w + 1) := by
    refine Finset.sum_lt_sum (fun v _ => ?_) ⟨w,mem_univ w,by omega⟩
    have := h v
    omega
  rw [sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  have hn' : n - 1 = 2 * (score B w + 1) := by omega
  have hpar : score B w + 1 = 2 * (n / 4) := by omega
  rw [hn',← Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc] at total
  rw [hpar,← Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc] at hlt
  have even : n * (score B w + 1) = 2 * (n * (n / 4)) := by
    rw [hpar,← Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc]
  omega

private theorem peak_of_win (hn : 3 ≤ n) (he : R ∪ B = boardEdges n)
    (hd : Disjoint R B) (count : R.card = B.card ∨ R.card = B.card + 1)
    (win : (graphOf B).maxDegree < (graphOf R).maxDegree) :
    Peak univ B := by
  have hr : R ⊆ boardEdges n := he ▸ subset_union_left
  have hb : B ⊆ boardEdges n := he ▸ subset_union_right
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨w,hw⟩ := (graphOf R).exists_maximal_degree_vertex
  have small : ∀ v, score B v + score B w + 2 ≤ n := by
    intro v
    have h₁ := score_partition he hd w
    have h₂ := (graphOf B).degree_le_maxDegree v
    rw [← score_graphOf hb v] at h₂
    rw [hw, ← score_graphOf hr w] at win
    omega
  rw [Peak,board_univ, card_univ,Fintype.card_fin]
  exact ⟨hb,w,mem_univ _,fun v _ => small v,low_degree hn he hd count w small⟩

private abbrev left (R B : Edges (Fin n)) := boardEdges n \ (R ∪ B)

private theorem extract (hN : 3 ≤ n) (passes : Bool) (fuel : ℕ) (turn : Bool)
    (hr : R ⊆ boardEdges n) (hb : B ⊆ boardEdges n) (hd : Disjoint R B)
    (hc : R.card = B.card + if turn then 0 else 1)
    (hf : (left R B).card ≤ fuel)
    (hw : FirstWins n 1 1
      (fun r b => (graphOf b).maxDegree < (graphOf r).maxDegree) fuel turn R B) :
    Play passes (left R B) (!turn) (fun s => Peak univ (B ∪ s)) := by
  induction fuel generalizing R B turn with
  | zero =>
    have h0 : left R B = ∅ := card_eq_zero.mp (by omega)
    have he : R ∪ B = boardEdges n :=
      Subset.antisymm (union_subset hr hb) (sdiff_eq_empty_iff_subset.mp h0)
    rw [h0]
    apply Play.done
    rw [union_empty]
    exact peak_of_win hN he hd (by split at hc <;> omega) hw
  | succ k ih =>
    rw [FirstWins] at hw
    rw [show boardEdges n \ (R ∪ B) = left R B from rfl] at hw
    by_cases h0 : left R B = ∅
    · simp only [h0, ↓reduceIte] at hw
      have he : R ∪ B = boardEdges n :=
        Subset.antisymm (union_subset hr hb) (sdiff_eq_empty_iff_subset.mp h0)
      rw [h0]
      apply Play.done
      rw [union_empty]
      exact peak_of_win hN he hd (by split at hc <;> omega) hw
    simp only [h0, ↓reduceIte] at hw
    have ne := nonempty_iff_ne_empty.mpr h0
    have one : min 1 (left R B).card = 1 := min_eq_left (card_pos.mpr ne)
    cases turn with
    | true =>
      simp only [↓reduceIte, one, Bool.not_true, Nat.add_zero] at hw hc ⊢
      obtain ⟨S,hs,h1,hstep⟩ := hw
      obtain ⟨x,rfl⟩ := card_eq_one.mp h1
      have hx := singleton_subset_iff.mp hs
      obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
      simp only [mem_union,not_or] at hn
      apply Play.take hx
      have cut : left (R ∪ {x}) B = (left R B).erase x := by
        simp only [left, union_singleton, insert_union, sdiff_insert]
      rw [←cut]
      apply ih false (union_subset hr (singleton_subset_iff.mpr hx')) hb
        (disjoint_union_left.mpr ⟨hd,disjoint_singleton_left.mpr hn.2⟩) _ _ hstep
      · simp [hn.1,hc]
      · rw [cut,card_erase_of_mem hx]
        omega
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,one,Bool.not_false] at hw hc ⊢
      apply Play.attack ne
      intro x hx
      obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
      simp only [mem_union, not_or] at hn
      have hstep := hw {x} (singleton_subset_iff.mpr hx) (card_singleton x)
      have cut : left R (B ∪ {x}) = (left R B).erase x := by
        simp only [left,union_singleton,union_insert,sdiff_insert]
      rw [←cut]
      have h := ih true hr (union_subset hb (singleton_subset_iff.mpr hx'))
        (disjoint_union_right.mpr ⟨hd,disjoint_singleton_right.mpr hn.1⟩)
        (by simp [hc,hn.2]) (by rw [cut,card_erase_of_mem hx]; omega) hstep
      simpa only [Bool.not_true,union_singleton,insert_union,union_insert] using h

/-- A strict first-player victory, expressed in terms of the other player's
    degrees. This direction does not require the option to pass. -/
theorem first_strategy (n : ℕ) (hn : 3 ≤ n) (h : AliceWinsStar n) (passes : Bool) :
    Play passes (boardEdges n) false (Peak univ) := by
  have a := extract hn passes (boardEdges n).card true
    (R := ∅) (B := ∅) (empty_subset _) (empty_subset _) (by simp) (by simp)
    (by simp [left]) h
  simpa [left] using a

/-- A defensive certificate rules out the original strict win. -/
theorem not_first (hn : 3 ≤ n)
    (h : Play true (board (univ : Finset (Fin n))) true (Cover univ)) :
    ¬ AliceWinsStar n := by
  intro ha
  rw [board_univ] at h
  have defense := h.normalize (fun _ _ h' => cover_down h') (Subset.refl _)
  obtain ⟨r,b,he,hd,hc,_,w,hw,hpeak,_⟩ :=
    defense.duel (first_strategy n hn ha false) (by decide)
  obtain ⟨x,hx,hxw⟩ := hc w hw
  have h₁ := hpeak x hx
  have h₂ := score_partition he hd w
  have h₃ := score_partition he hd x
  simp only [card_univ,Fintype.card_fin] at h₁ hxw
  omega

end Star
