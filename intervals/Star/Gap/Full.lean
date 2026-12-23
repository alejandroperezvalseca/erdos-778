/- Passing from the classification to the stronger first-player strategy
   on a complete board in the one residue where counting alone is insufficient. -/
import Star.Gap.Closure

open Finset Erdos778
namespace Star.Gap
variable {H : Finset ℕ} {n : ℕ} {L : List Tile}

theorem board_size (H : Finset ℕ) : (board H).card = H.card.choose 2 := by
  let e : Fin H.card ≃ H := Fintype.equivOfCardEq (by simp)
  let f : Fin H.card → ℕ := fun x => e x
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hi : ∀ i ∈ univ, f i ∈ H := fun i _ => (e i).property
  have hs : ∀ x ∈ H, ∃ i ∈ univ, f i = x := by
    intro x hx
    refine ⟨e.symm ⟨x,hx⟩,mem_univ _,?_⟩
    simp [f]
  rw [← image_board hf hi hs,card_image_of_injective _ (lift_edges hf),board_univ,
    card_boardEdges]

theorem board_degree {x : ℕ} (hx : x ∈ H) : score (board H) x + 1 = H.card := by
  have no : x ∉ H.erase x := notMem_erase _ _
  have split := board_insert no
  rw [insert_erase hx] at split
  rw [split,score_add (no_spokes no),score_out (Subset.refl _) no,score_row,
    card_erase_of_mem hx]
  have := card_pos.mpr (show H.Nonempty from ⟨_,hx⟩)
  simp; omega

theorem unit_start (h : (⟨2,[0],[],false⟩ : Tile) ∈ L) : UnitStart L := by
  rintro G he hr ⟨w,hw⟩
  let f := Equiv.swap 0 w
  refine ⟨_,h,∅,by simp [Apart],by simp,f,?_⟩
  rw [pad_empty]
  refine Pos.ext ?_ ?_ hr
  · simp [he,Pos.lab,Tile.pos]
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    change G.p (f j) = (List.count (f.symm (f j)) [0] : ℤ)
    have h0 : f 0 = w := Equiv.swap_apply_left ..
    have same : w = f j ↔ 0 = j := by rw [← h0]; exact f.injective.eq_iff
    simp [hw,same,List.count_cons]

theorem no_complete (small : ∀ t ∈ L, t.Valid ∧ t.es.length < 21)
    {G : Pos} (hn : 7 ≤ H.card) (hg : G.free = board H) (h : Listed L G) : False := by
  obtain ⟨t,ht,X,hx,hv,f,rfl⟩ := h
  obtain ⟨v,lt⟩ := small _ ht
  by_cases ne : X.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have h0 := hx.excl (show 0 < t.n by have := v.two; omega)
    have h1 := hx.excl (show 1 < t.n by have := v.two; omega)
    have none : score t.pos.free i = 0 := score_out v.inside.1 (by simp [hx i hi])
    have deg : score (board H) (f i) = 2 := by
      rw [← hg]
      change score (((t.pos.pad X).free).image (Sym2.map f)) (f i) = _
      rw [image_score f.injective]
      change score (t.pos.free ∪ strip 0 1 X) i = 2
      rw [score_add (strip_disjoint v.inside hx),none,strip,score_add (disj_rows h0 h1),
        score_row,score_row]
      have h := hx i hi
      have := v.two
      simp [hi,show i ≠ 0 by omega,show i ≠ 1 by omega]
    by_cases hm : f i ∈ H
    · have := board_degree hm; omega
    · rw [score_out (Subset.refl _) hm] at deg
      contradiction
  · rw [not_nonempty_iff_eq_empty.mp ne,pad_empty] at hg
    have card := congrArg Finset.card hg
    change (t.pos.free.image (Sym2.map f)).card = (board H).card at card
    rw [card_image_of_injective _ (lift_edges f.injective),board_size] at card
    have b : t.pos.free.card ≤ t.es.length := by
      exact (List.toFinset_card_le (l := t.es.map edge)).trans_eq (List.length_map edge)
    have c := Nat.choose_le_choose 2 hn
    have val : Nat.choose 7 2 = 21 := by decide
    omega

def credit (H : Finset ℕ) (i : ℕ) : ℤ :=
  if i ∈ H then ((H.card-1)/2 : ℕ) else 0

def initial (H : Finset ℕ) : Pos := ⟨board H,credit H,true⟩

theorem initial_legal (hm : H.card % 4 = 3) : Legal (initial H) H := by
  refine ⟨Subset.refl _,fun i hi => by simp [initial,credit,hi],?_⟩
  have eq : H.card * ((H.card-1)/2) = H.card.choose 2 := by
    rw [Nat.choose_two_right]
    have h : H.card-1 = (H.card-1)/2 * 2 := by omega
    conv => rhs; rw [h,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simp only [initial,credit,board_size,↓reduceIte,add_zero]
  rw [Finset.sum_congr (s₂:=H) (g:=fun _ => (((H.card-1)/2 : ℕ) : ℤ)) rfl
    (fun i hi => ite_eq_left hi),sum_const,nsmul_eq_mul,← Nat.cast_mul,eq]

def Raised (H : Finset ℕ) (A : Cells) : Prop :=
  A ⊆ board H ∧ ∃ w ∈ H, (∀ i ∈ H, score A i + score A w + 2 ≤ H.card) ∧
    2 * score A w + 4 ≤ H.card

theorem raise_peak (base : UnitStart L) (cover : ∀ t ∈ L, Covered L t)
    (small : ∀ t ∈ L, t.Valid ∧ t.es.length < 21)
    (hn : 7 ≤ H.card) (hm : H.card % 4 = 3)
    (h : Play false (board H) false (Peak H)) : Play false (board H) false (Raised H) := by
  have w : Play false (board H) false (Wins 1 (credit H)) := by
    apply h.weaken
    rintro A _ ⟨sub,x,hx,hall,hw,_⟩
    have h1 : 1 ≤ gain (credit H) A x := by simp [gain,credit,hx]; omega
    refine ⟨x,h1,fun i => ?_⟩
    by_cases hi : i ∈ H
    · specialize hall i hi
      simp [gain,credit,hi,hx]
      omega
    · simp [gain,credit,hx,hi,score_out sub hi]
      omega
  have s : Play false (board H) false (Wins 2 (credit H)) := by
    by_contra hs
    have mid : Middle (initial H) := ⟨w,hs⟩
    exact no_complete small hn rfl (classify base cover (initial_legal hm) mid)
  apply s.weaken
  rintro A sub ⟨x,hx,ha⟩
  have xm : x ∈ H := by
    by_contra no
    simp [gain,credit,no] at hx
    omega
  simp only [gain,credit,ite_eq_left xm] at hx
  refine ⟨sub,x,xm,fun i hi => ?_,by omega⟩
  specialize ha i
  simp [gain,credit,hi,xm] at ha
  omega

end Star.Gap
