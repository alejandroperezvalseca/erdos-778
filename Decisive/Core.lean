/- A prescribed edge can be made decisive against any strict winning
   strategy of the first player. -/
import Star.Copy

open Finset Erdos778 Star
namespace Decisive
variable {n : ℕ} {e : Sym2 (Fin n)} {A B : Edges (Fin n)}

/-- With these red edges the complementary blue graph wins strictly. -/
def Low (A : Edges (Fin n)) : Prop :=
  ∃ z, (∀ i, score A i + score A z + 2 ≤ n) ∧ 2 * score A z + 3 ≤ n

theorem Low.down (h : Low B) (sub : A ⊆ B) : Low A := by
  obtain ⟨z,hz,h0⟩ := h
  have h1 := score_mono sub z
  exact ⟨z,fun i => by have := score_mono sub i; specialize hz i; omega,by omega⟩

/-- Bob plays second. Disregarding one specified edge in the red
    graph leaves a strict blue win. -/
theorem prescribe (hn : 3 ≤ n) (h : AliceWinsStar n) (he : e ∈ boardEdges n) :
    Play false (boardEdges n) true (fun A => Low (A.erase e)) := by
  have hm : Play true ((boardEdges n).erase e) true (Peak univ) := by
    rw [← board_univ] at he ⊢
    exact copy_after_edge hn h (by simp) he
  have side := Play.half ({e} : Edges (Fin n))
  have hd : Disjoint ((boardEdges n).erase e) ({e} : Edges (Fin n)) := by simp
  have join : Play true (boardEdges n) true (fun A => Low (A.erase e)) := by
    have hu : (boardEdges n).erase e ∪ {e} = boardEdges n := by
      rw [union_singleton,insert_erase he]
    rw [← hu]
    apply Play.merge hm side hd (Or.inl rfl)
    rintro a b ⟨_,z,_,hz,h0,_⟩ ⟨sub,_⟩
    have small : Low a := by
      simp only [mem_univ,forall_const,card_univ,Fintype.card_fin] at hz h0
      exact ⟨z,hz,h0⟩
    apply small.down
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact (mem_union.mp hx).resolve_right (fun hb => hne (mem_singleton.mp (sub hb)))
  exact join.normalize (fun _ _ sub h' => h'.down (erase_subset_erase _ sub)) (Subset.refl _)

/-- The red vertex a strictly exceeds every blue degree. -/
def Beats (A : Edges (Fin n)) (a : Fin n) : Prop :=
  ∀ i, n ≤ score A a + score A i

/-- A witnessed tight result. The red maximum is unique at a and
    a red minimum is attained at z. -/
structure Tight (A : Edges (Fin n)) (e : Sym2 (Fin n)) (a z : Fin n) : Prop where
  red : e ∈ A
  ends : e = s(a,z)
  distinct : a ≠ z
  high : ∀ i, i ≠ a → score A i < score A a
  low : ∀ i, score A z ≤ score A i
  margin : score A a + score A z = n
  flip : Low (A.erase e)

private theorem loss (he : e ∈ A) (v : Fin n) :
    score A v ≤ score (A.erase e) v + 1 := by
  have h := score_insert (A.erase e) e v
  rwa [insert_erase he] at h

private theorem lost (he : e ∈ A) {v : Fin n}
    (lt : score (A.erase e) v < score A v) : v ∈ e := by
  by_contra hn
  have eq := score_insert_of_notMem (A:=A.erase e) hn
  rw [insert_erase he] at eq
  omega

theorem tight {a : Fin n} (he : e ∈ boardEdges n) (win : Beats A a)
    (flip : Low (A.erase e)) : ∃ z, Tight A e a z := by
  obtain ⟨z,cap,small⟩ := flip
  have h := win z
  have g := cap a
  have mem : e ∈ A := by
    by_contra hh
    rw [erase_eq_of_notMem hh] at g
    omega
  have ha := loss mem a
  have hz := loss mem z
  have ne : a ≠ z := by rintro rfl; omega
  have ma : a ∈ e := lost mem (by omega)
  have mz : z ∈ e := lost mem (by omega)
  have eq : e = s(a,z) := by
    rw [← board_univ] at he
    obtain ⟨x,_,y,_,_,rfl⟩ := endpoints he
    rcases Sym2.mem_iff.mp ma with rfl|rfl <;>
      rcases Sym2.mem_iff.mp mz with rfl|rfl <;>
      first | contradiction | rfl | exact Sym2.eq_swap
  refine ⟨z,mem,eq,ne,?_,?_,by omega,z,cap,small⟩
  · intro i hi
    by_cases hzi : i = z
    · subst i
      omega
    have hn : i ∉ e := by rw [eq]; simp [hi,hzi]
    have h' := score_insert_of_notMem (A:=A.erase e) hn
    rw [insert_erase mem] at h'
    specialize cap i
    omega
  · intro i
    have := win i
    omega

end Decisive
