/-
The odd-order exception in the star transfer.  Coordinates are labelled
by natural numbers. Unused labels have zero credit and no free edges.
Credit is the final excess of red degree over its quota if all remaining
edges were red. Each subsequent blue move decreases it at both endpoints.
-/
import Star.Two
import Mathlib.Logic.Equiv.Fintype

open Finset
namespace Star.Gap

abbrev Cells := Edges ℕ
abbrev Load := ℕ → ℤ
abbrev Perm := Equiv.Perm ℕ

structure Pos where
  free : Cells
  p : Load
  red : Bool

def gain (p : Load) (A : Cells) (i : ℕ) : ℤ := p i - score A i

/-- The two thresholds differ only on a strict win of height one. -/
def Wins (h : ℤ) (p : Load) (A : Cells) : Prop :=
  ∃ w, h ≤ gain p A w ∧ ∀ i, 1 ≤ gain p A w + gain p A i

def Middle (G : Pos) : Prop :=
  Play false G.free (!G.red) (Wins 1 G.p) ∧ ¬ Play false G.free (!G.red) (Wins 2 G.p)

/-- Target for the player whose turn it is, measured against the opponent's
    eventual set A. For blue we ask for a witness at height at least one. -/
def Bound (k : ℤ) (p : Load) (A : Cells) : Prop :=
  ∃ w, k + 1 ≤ gain p A w ∧ ∀ i, k ≤ gain p A w + gain p A i

def Pos.k (G : Pos) : ℤ := if G.red then 1 else 0
def Pos.margin (G : Pos) (i : ℕ) : ℤ :=
  if G.red then G.p i else (score G.free i : ℤ) - G.p i

theorem Bound.down {k : ℤ} {p : Load} {A B : Cells} (sub : A ⊆ B)
    (h : Bound k p B) : Bound k p A := by
  obtain ⟨w, hw, hi⟩ := h
  have le (i : ℕ) : gain p B i ≤ gain p A i := by
    unfold gain
    have := score_mono sub i
    omega
  exact ⟨w, hw.trans (le w), fun i => (hi i).trans (add_le_add (le w) (le i))⟩

theorem excludes {G : Pos}
    (c : Play true G.free false (Bound G.k G.margin)) : ¬ Middle G := by
  intro m
  have h := c.normalize (fun _ _ => Bound.down) (Subset.refl _)
  cases G with
  | mk E p r =>
    cases r with
    | true => exact m.2 h
    | false =>
      obtain ⟨A,B,ha,hd,⟨w,_,hw⟩,⟨z,_,hz⟩⟩ := m.1.duel h (by change true ≠ false; decide)
      have hs (i : ℕ) : score A i + score B i = score E i := by
        rw [← score_add hd, ha]
      specialize hw z
      specialize hz w
      simp only [gain,Pos.margin,Pos.k,Bool.false_eq_true,↓reduceIte] at hw hz
      have := hs w
      have := hs z
      omega

def point (e : Sym2 ℕ) (i : ℕ) : ℤ := if i ∈ e then 1 else 0

def Pos.put (G : Pos) (e : Sym2 ℕ) : Pos :=
  ⟨insert e G.free, fun i => G.p i + if G.red then point e i else 0, !G.red⟩

structure Legal (G : Pos) (H : Finset ℕ) : Prop where
  sub : G.free ⊆ board H
  zero : ∀ i, i ∉ H → G.p i = 0
  total : ∑ i ∈ H, G.p i = (G.free.card : ℤ) + if G.red then 0 else 1

theorem endgame {G : Pos} {H} (h : Legal G H) (m : Middle G) (z : G.free = ∅) :
    G.red = false ∧ ∃ w, ∀ i, G.p i = if w = i then 1 else 0 := by
  obtain ⟨B,hB,w,hw,hi⟩ := m.1.one_result
  have eb : B = ∅ := by simpa [z] using hB
  simp only [eb,gain,score_empty,Nat.cast_zero,sub_zero] at hw hi
  have hw' : G.p w ≤ 1 := by
    by_contra! h'
    apply m.2
    rw [z]
    apply Play.done
    simpa only [Wins,gain,score_empty,Nat.cast_zero,sub_zero] using
      (show ∃ x, 2 ≤ G.p x ∧ ∀ i, 1 ≤ G.p x + G.p i from ⟨w,by omega,hi⟩)
  have hpos (i) : 0 ≤ G.p i := by have := hi i; omega
  have mem : w ∈ H := by by_contra hn; have := h.zero w hn; omega
  have t := h.total
  rw [z,card_empty] at t
  have a := sum_erase_add H G.p mem
  have b := Finset.sum_nonneg (s := H.erase w) (fun i _ => hpos i)
  have r : G.red = false := by cases g : G.red <;> simp [g] at t ⊢; omega
  refine ⟨r,w,fun i => ?_⟩
  split
  · subst i; omega
  · rename_i hne
    by_cases hmem : i ∈ H
    · have eq : ∑ j ∈ H.erase w, G.p j = 0 := by simp [r] at t; omega
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).mp eq i
        (mem_erase.mpr ⟨Ne.symm hne,hmem⟩)
    · exact h.zero i hmem

private theorem score_after {e : Sym2 ℕ} {B : Cells} (hn : e ∉ B) (p : Load) :
    (fun i => gain p (insert e B) i) = gain (fun i => p i - point e i) B := by
  funext i
  simp only [gain,point,score,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hn])]
    omega
  · omega

private theorem move_blue {E : Cells} {e : Sym2 ℕ} {h : ℤ} {p : Load}
    (s : Play false (E.erase e) false (fun A => Wins h p (insert e A))) :
    Play false (E.erase e) false (Wins h (fun i => p i - point e i)) := by
  apply s.weaken
  intro B hB hp
  have hn : e ∉ B := fun h' => notMem_erase _ _ (hB h')
  have eq := score_after hn p
  unfold Wins at *
  rw [← eq]
  exact hp

private theorem undo_blue {E : Cells} {e : Sym2 ℕ} {h : ℤ} {p : Load}
    (s : Play false (E.erase e) false (Wins h (fun i => p i - point e i))) :
    Play false (E.erase e) false (fun A => Wins h p (insert e A)) := by
  apply s.weaken
  intro B hB hp
  have hn : e ∉ B := fun h' => notMem_erase _ _ (hB h')
  have eq := score_after hn p
  unfold Wins at *
  rw [← eq] at hp
  exact hp

private theorem step_exists {E : Cells} {r : Bool} {p : Load}
    (ne : E.Nonempty) (m : Middle ⟨E,p,r⟩) :
    ∃ e ∈ E, Middle ⟨E.erase e,fun i => p i - if r then 0 else point e i,!r⟩ := by
  obtain ⟨a,b⟩ := m
  cases r with
  | true =>
    change Play false E false (Wins 1 p) at a
    cases a with
    | done => simp at ne
    | skip h => contradiction
    | take hx ht =>
      exact ⟨_,hx,by simpa [Middle] using
        (And.intro ht (show ¬ Play false _ true (Wins 2 p) from fun k => b (.take hx k)))⟩
  | false =>
    change Play false E true (Wins 1 p) at a
    cases a with
    | done => simp at ne
    | attack _ hs =>
      by_contra h
      apply b
      apply Play.attack ne
      intro e he
      apply undo_blue
      by_contra h'
      exact h ⟨e,he,move_blue (hs e he),h'⟩

theorem descend {G : Pos} {H} (h : Legal G H) (m : Middle G) (ne : G.free.Nonempty) :
    ∃ T : Pos, ∃ e : Sym2 ℕ, ¬ e.IsDiag ∧ e ∉ T.free ∧ G = T.put e ∧
      T.free.card < G.free.card ∧ Legal T H ∧ Middle T := by
  obtain ⟨e, he, hm⟩ := step_exists (E := G.free) (p := G.p) (r := G.red) ne m
  let T : Pos := ⟨G.free.erase e,fun i => G.p i - if G.red then 0 else point e i,!G.red⟩
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := endpoints (h.sub he)
  refine ⟨T, s(x,y), by simpa using hxy, notMem_erase _ _,?_, card_erase_lt_of_mem he,?_,hm⟩
  · simp only [T,Pos.put,insert_erase he,Bool.not_not]
    cases G with
    | mk E p r => cases r <;> simp
  constructor
  · exact (erase_subset _ _).trans h.sub
  · intro i hi
    have hix : i ≠ x := by rintro rfl; contradiction
    have hiy : i ≠ y := by rintro rfl; contradiction
    simp [T,h.zero i hi,point,hix,hiy]
  · have total := h.total
    have cn := card_pos.mpr ne
    have cp : ∑ i ∈ H, point s(x,y) i = 2 := by
      have e1 (i) : point s(x,y) i =
          (if x = i then 1 else 0) + (if y = i then 1 else 0 : ℤ) := by
        simp only [point,Sym2.mem_iff]
        split_ifs <;> omega
      simp_rw [e1]
      rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
      simp [hx,hy]
    cases g : G.red <;> simp only [T,g, card_erase_of_mem he,Bool.not_true,
      Bool.not_false,Bool.false_eq_true, ↓reduceIte,sum_sub_distrib,cp,sum_const_zero] at total ⊢ <;>
      omega

end Star.Gap
