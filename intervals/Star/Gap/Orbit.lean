/- A finite list represents infinitely many boards by adding an arbitrary
   even set of new columns at vertices 0 and 1, and permuting the labels. -/
import Star.Gap.Plan

open Finset
namespace Star.Gap

def Listed (L : List Tile) (G : Pos) : Prop :=
  ∃ T ∈ L, ∃ X : Finset ℕ, Apart T.n X ∧ X.card % 2 = 0 ∧
    ∃ f : Perm, G = (T.pos.pad X).lab f

variable {L : List Tile} {G : Pos} {T : Tile} {X : Finset ℕ}

theorem Listed.lab (h : Listed L G) (f : Perm) : Listed L (G.lab f) := by
  obtain ⟨t,ht,X,hx,he,g,rfl⟩ := h
  exact ⟨t,ht,X,hx,he,g.trans f,lab_lab _ _ _⟩

def Tile.spread (T : Tile) : ℕ → Tile
  | 0 => T
  | d+1 => (T.spread d).grow

theorem Tile.spread_n (T : Tile) (d : ℕ) : (T.spread d).n = T.n + 2*d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [spread,grow,ih]; omega

theorem listed_spread (ht : T ∈ L) (hn : 2 ≤ T.n) {d : ℕ}
    (hx : Apart (T.spread d).n X) (he : X.card % 2 = 0) :
    Listed L ((T.spread d).pos.pad X) := by
  induction d generalizing X with
  | zero => exact ⟨T,ht,X,hx,he,Equiv.refl _,(lab_refl _).symm⟩
  | succ d ih =>
    let k := (T.spread d).n
    have hk : 2 ≤ k := by unfold k; rw [Tile.spread_n]; omega
    let A : Finset ℕ := {k,k+1}
    change Apart (k+2) X at hx
    have hd : Disjoint A X := disjoint_insert_left.mpr
      ⟨hx.excl (by omega),disjoint_singleton_left.mpr (hx.excl (by omega))⟩
    have ha : A.card = 2 := card_pair (by omega)
    rw [Tile.spread, Tile.pos_grow _ hk, pad_pad _ hd (by omega)]
    apply ih
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · simp only [A,mem_insert,mem_singleton] at hi
        change k ≤ i
        omega
      · exact le_trans (Nat.le_add_right k 2) (hx i hi)
    · rw [card_union_of_disjoint hd,ha]
      omega

/-- A list supplies a permutation on a finite initial segment.
    Labels outside the segment stay fixed. -/
def name (n : ℕ) (u : List ℕ) (i : ℕ) : ℕ := if i < n then u[i]?.getD 0 else i

theorem perm_of_list {n : ℕ} {u : List ℕ}
    (hp : ((List.range n).map (name n u)).Perm (List.range n)) :
    Function.Bijective (name n u) := by
  have maps (i) (hi : i < n) : name n u i < n := by
    exact List.mem_range.mp (hp.mem_iff.mp
      (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  have inj := (List.nodup_map_iff_inj_on List.nodup_range).mp
    (hp.nodup_iff.mpr List.nodup_range)
  constructor
  · intro i j h
    by_cases hi : i < n
    · by_cases hj : j < n
      · exact inj i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) h
      · have := maps i hi
        rw [h, name,ite_eq_right hj] at this
        contradiction
    rw [name,ite_eq_right hi] at h
    by_cases hj : j < n
    · have := maps j hj; omega
    · rwa [name,ite_eq_right hj] at h
  · intro i
    by_cases hi : i < n
    · obtain ⟨j,_,hj⟩ := List.mem_map.mp (hp.mem_iff.mpr (List.mem_range.mpr hi))
      exact ⟨j,hj⟩
    · exact ⟨i,by simp [name,hi]⟩

def turnLink (f : ℕ → ℕ) (a : Link) : Link :=
  if f a.1 < f a.2 then (f a.1,f a.2) else (f a.2,f a.1)

theorem turn_cells (f : ℕ → ℕ) (s : Links) :
    cells (s.map (turnLink f)) = (cells s).image (Sym2.map f) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons,cells_cons,cells_cons,ih,image_insert]
    have eq : edge (turnLink f a) = (edge a).map f := by
      unfold turnLink
      split
      · rfl
      · exact Sym2.eq_swap
    rw [eq]

/-- Test that U becomes T after a change of labels. When there are
    still columns in reserve, the two attachment points must be preserved. -/
def identifies (T U : Tile) (pin : Bool) (u : List ℕ) : Bool :=
  let f := name T.n u
  decide (U.n ≤ T.n) && (T.red == U.red) &&
  ((List.range T.n).map f).isPerm (List.range T.n) &&
  (!pin || ((f 0 == 0 && f 1 == 1) || (f 0 == 1 && f 1 == 0))) &&
  (U.marks.map f).isPerm T.marks && (U.es.map (turnLink f)).isPerm T.es

theorem identify_sound {U : Tile} {pin : Bool} {u : List ℕ}
    (h : identifies T U pin u) (hx : Apart T.n X) (hz : pin = false → X = ∅) :
    U.n ≤ T.n ∧ ∃ f : Perm, T.pos.pad X = (U.pos.pad X).lab f := by
  simp only [identifies,Bool.and_eq_true, decide_eq_true_eq,beq_iff_eq,
    List.isPerm_iff,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hle,ht⟩,hp⟩,hh⟩,hm⟩,hc⟩ := h
  let f := Equiv.ofBijective (name T.n u) (perm_of_list hp)
  have he : T.pos = U.pos.lab f := by
    refine Pos.ext ?_ ?_ ht
    · change cells T.es = (cells U.es).image (Sym2.map f)
      rw [← same_cells hc,turn_cells]
      rfl
    · intro i
      obtain ⟨j,rfl⟩ := f.surjective i
      change ((T.marks.count (f j)) : ℤ) = ((U.marks.count (f.symm (f j))) : ℤ)
      change (U.marks.map f).Perm T.marks at hm
      rw [Equiv.symm_apply_apply,← hm.count_eq, List.count_map_of_injective _ _ f.injective]
  refine ⟨hle, f, ?_⟩
  rcases hh with h | h
  · simp [hz h,he]
  · have eq : X.image f = X := by
      convert image_id (s:=X) using 1
      apply image_congr
      intro i hi
      change name T.n u i = i
      simp [name,(hx i hi).not_gt]
    rw [lab_pad (f := f) _ _ h,eq,he]

def refers (L : List Tile) (T : Tile) (pin : Bool) (index d : ℕ) (u : List ℕ) : Bool :=
  match L[index]? with
  | none => false
  | some S => decide (2 ≤ S.n) && identifies T (S.spread d) pin u

theorem refers_sound {index d} {u : List ℕ} {pin : Bool}
    (h : refers L T pin index d u) (hx : Apart T.n X) (he : X.card % 2 = 0)
    (hz : pin = false → X = ∅) : Listed L (T.pos.pad X) := by
  unfold refers at h
  split at h
  · contradiction
  · rename_i S hs
    obtain ⟨hn,hi⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hle,f,hf⟩ := identify_sound hi hx hz
    rw [hf]
    exact (listed_spread (List.mem_of_getElem? hs) (of_decide_eq_true hn)
      (hx.mono hle) he).lab f

end Star.Gap
