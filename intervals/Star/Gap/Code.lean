/- A concrete small board, with an ordered pair for each edge.
   A vertex occurs in 'marks' once for every unit of its credit. -/
import Star.Gap.Relabel

open Finset
namespace Star.Gap

abbrev Link := ℕ × ℕ
abbrev Links := List Link

def edge (a : Link) : Sym2 ℕ := s(a.1,a.2)
def cells (L : Links) : Cells := (L.map edge).toFinset
def pts (L : Links) : List ℕ := L.flatMap fun a => [a.1,a.2]

@[simp] theorem cells_nil : cells [] = ∅ := rfl
@[simp] theorem cells_cons (e : Link) (L : Links) :
    cells (e :: L) = insert (edge e) (cells L) := by simp [cells]
@[simp] theorem cells_append (A B : Links) :
    cells (A ++ B) = cells A ∪ cells B := by simp [cells]
@[simp] theorem mem_cells {e : Sym2 ℕ} {L : Links} :
    e ∈ cells L ↔ ∃ a ∈ L, edge a = e := by simp [cells]

def ordered (a : Link) : Bool := decide (a.1 < a.2)

theorem link_inj {a b : Link} (ha : ordered a) (hb : ordered b)
    (h : edge a = edge b) : a = b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨u,v⟩ := b
  simp only [ordered,decide_eq_true_eq] at ha hb
  simp only [edge,Sym2.eq_iff] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · omega

theorem mem_ordered {a : Link} {L : Links} (ha : ordered a)
    (hl : ∀ b ∈ L, ordered b = true) : edge a ∈ cells L ↔ a ∈ L := by
  rw [mem_cells]
  constructor
  · rintro ⟨b,hb,h⟩
    rwa [link_inj ha (hl b hb) h.symm]
  · exact fun h => ⟨a,h,rfl⟩

theorem count_pts {a : Link} (ha : ordered a) (L : Links) (i : ℕ) :
    ((pts (a::L)).count i : ℤ) = ((pts L).count i : ℤ) + point (edge a) i := by
  obtain ⟨x,y⟩ := a
  simp only [ordered,decide_eq_true_eq] at ha
  change (((x :: y :: pts L).count i : ℕ) : ℤ) = _
  simp only [List.count_cons,beq_iff_eq,point,edge,Sym2.mem_iff]
  split_ifs <;> omega

theorem degree_pts {L : Links} (nd : L.Nodup)
    (ord : ∀ b ∈ L, ordered b = true) (i : ℕ) : score (cells L) i = (pts L).count i := by
  induction L with
  | nil => simp [pts]
  | cons a L ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nd
    have al := ord a (List.mem_cons_self ..)
    have dl : ∀ b ∈ L, ordered b = true := fun b h => ord b (List.mem_cons_of_mem _ h)
    have fresh := mt (mem_ordered al dl).mp ha
    have eq := count_pts al L i
    rw [← ih nd dl] at eq
    rw [cells_cons]
    simp only [score,filter_insert,point] at eq ⊢
    split
    · rename_i h
      rw [card_insert_of_notMem (by simp [fresh])]
      rw [ite_eq_left h] at eq
      omega
    · rename_i h
      rw [ite_eq_right h] at eq
      omega

structure Tile where
  n : ℕ
  marks : List ℕ
  es : Links
  red : Bool
  deriving Repr

namespace Tile

def pos (T : Tile) : Pos := ⟨cells T.es,fun i => (T.marks.count i : ℤ),T.red⟩
def ok (T : Tile) : Bool :=
  decide (2 ≤ T.n) && T.marks.all (· < T.n) &&
  T.es.all (fun a => ordered a && decide (a.2 < T.n)) && decide T.es.Nodup

structure Valid (T : Tile) : Prop where
  two : 2 ≤ T.n
  mark : ∀ i ∈ T.marks, i < T.n
  ord : ∀ a ∈ T.es, ordered a = true
  ends : ∀ a ∈ T.es, a.2 < T.n
  nodup : T.es.Nodup

theorem valid {T : Tile} (h : T.ok) : T.Valid := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hc,hm⟩,he⟩,hn⟩ := h
  exact ⟨hc,hm,fun a ha => (he a ha).1,fun a ha => (he a ha).2,hn⟩

theorem Valid.first {T : Tile} (h : T.Valid) (a) (ha : a ∈ T.es) : a.1 < T.n := by
  have lt := h.ord a ha
  simp only [ordered,decide_eq_true_eq] at lt
  exact lt.trans (h.ends a ha)

theorem Valid.inside {T : Tile} (h : T.Valid) : Inside T.pos T.n := by
  constructor
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_cells.mp he
    have lt := h.ord a ha
    simp only [ordered,decide_eq_true_eq] at lt
    exact mem_board.mpr ⟨mem_range.mpr (h.first a ha),mem_range.mpr (h.ends a ha),lt.ne⟩
  · intro i hi
    have hn : i ∉ T.marks := fun h' => hi.not_gt (h.mark i h')
    simp [pos,List.count_eq_zero_of_not_mem hn]

def put (T : Tile) (a : Link) : Tile :=
  ⟨T.n+2, if T.red then a.1 :: a.2 :: T.marks else T.marks, a::T.es,!T.red⟩

theorem pos_put (T : Tile) {a} (h : ordered a) :
    (T.put a).pos = T.pos.put (edge a) := by
  refine Pos.ext (cells_cons a T.es) ?_ rfl
  intro i
  simp only [ordered,decide_eq_true_eq] at h
  simp only [put,pos,Pos.put,point,edge,Sym2.mem_iff]
  cases T.red
  · simp
  · simp only [↓reduceIte,List.count_cons,beq_iff_eq]
    split_ifs <;> omega

def grow (T : Tile) : Tile :=
  ⟨T.n + 2, 0 :: 1 :: T.n :: (T.n+1) :: T.marks,
   (0,T.n) :: (1,T.n) :: (0,T.n+1) :: (1,T.n+1) :: T.es,T.red⟩

theorem pos_grow (T : Tile) (h : 2 ≤ T.n) :
    T.grow.pos = T.pos.pad {T.n,T.n+1} := by
  refine Pos.ext ?_ ?_ rfl
  · ext e
    simp only [grow,pos,Pos.pad,cells_cons,strip,spokes,mem_union,mem_insert,
      image_insert,image_singleton,mem_singleton,edge]
    tauto
  · intro i
    have hc : ({T.n,T.n+1} : Finset ℕ).card = 2 := card_pair (by omega)
    simp only [grow,pos,Pos.pad,bonus,List.count_cons,beq_iff_eq,hc,mem_insert,mem_singleton]
    split_ifs <;> omega

end Tile
end Star.Gap
