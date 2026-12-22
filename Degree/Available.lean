/- The greedy edge has two positive weights while the target is out of reach. -/
import Degree.Variance

open Finset Erdos778 Star
noncomputable section
namespace Degree
variable {n : ℕ} {a : ℝ} {y : Fin n → ℝ} {U : Edges (Fin n)}

theorem full_size (m : ℕ) :
    2 * ((boardEdges m).card : ℝ) = (m : ℝ)^2-m := by
  have f (i : Fin m) : (score (boardEdges m) i : ℝ) = (m:ℝ) - 1 :=
    eq_sub_of_add_eq (by exact_mod_cast score_full i)
  have he : (∑ i, (score (boardEdges m) i : ℝ)) = 2 * ((boardEdges m).card : ℝ) :=
    by exact_mod_cast sum_score (Subset.refl (boardEdges m))
  simp only [f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [← he]; ring

theorem size (S : Finset (Fin n)) :
    2 * ((board S).card : ℝ) = (S.card : ℝ)^2-S.card := by
  let e : Fin S.card ≃ S := Fintype.equivOfCardEq (by simp)
  let g : Fin S.card → Fin n := fun i => e i
  have hg : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  have hi : ∀ i ∈ univ, g i ∈ S := fun i _ => (e i).property
  have hs : ∀ x ∈ S, ∃ i ∈ univ, g i = x := by
    intro x hx
    refine ⟨e.symm ⟨x,hx⟩,mem_univ _,?_⟩
    simp [g]
  rw [← image_board hg hi hs,card_image_of_injective _ (lift_edges hg),board_univ]
  exact full_size _

theorem many (hn : 3 ≤ n) (ha : 0 < a) (hy : ∑ i, y i = 0)
    (low : ∀ i, y i < a) : n < 2 * #{i | -a < y i} := by
  have ne : ∃ i, -a < y i := by
    by_contra! h
    have le := sum_le_sum (s:=univ) (fun i _ => h i)
    simp only [hy,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
    nlinarith
  obtain ⟨j,hj⟩ := ne
  have h : (∑ i, y i) < ∑ i, ((if -a < y i then 2*a else 0) - a) := by
    apply sum_lt_sum
    · intro i _
      split_ifs with h
      · linarith [low i]
      · linarith
    · exact ⟨j,mem_univ _,by rw [ite_eq_left hj]; linarith [low j]⟩
  rw [hy,sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have : (n : ℝ) < 2 * (#{i | -a < y i} : ℝ) := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith
  exact_mod_cast this

theorem enough (hn : 3 ≤ n) (few : 8 * (((boardEdges n).card : ℝ) - U.card) < (n:ℝ)^2-1) :
    2 ≤ U.card := by
  have h : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have : 1 < (U.card : ℝ) := by nlinarith [full_size n]
  exact_mod_cast (show 1 < U.card by exact_mod_cast this)

theorem available (hn : 3 ≤ n) (ha : 0 < a) (hy : ∑ i, y i = 0)
    (low : ∀ i, y i < a) (sub : U ⊆ boardEdges n)
    (few : 8 * (((boardEdges n).card : ℝ) - U.card) < (n:ℝ)^2-1) :
    ∃ e ∈ U, (∀ x ∈ e, 0 < weight a (y x)) ∧ ∀ f ∈ U, mass a y f ≤ mass a y e := by
  let S := univ.filter (fun i => -a < y i)
  have hn' : (n:ℝ)+1 ≤ 2*(S.card:ℝ) := by
    exact_mod_cast (show n+1 ≤ 2*S.card from many hn ha hy low)
  have hs : ¬ board S ⊆ boardEdges n \ U := by
    intro h
    have ge : 0 ≤ (n:ℝ) := by positivity
    have cp := card_le_card h
    rw [card_sdiff_of_subset sub] at cp
    have cp' : ((board S).card:ℝ) ≤ ((boardEdges n).card:ℝ)-U.card := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (Nat.le_sub_iff_add_le (card_le_card sub)).mp cp
    nlinarith [size S]
  obtain ⟨g,hg,hgu⟩ := not_subset.mp hs
  obtain ⟨x,hx,z,hz,hxz,rfl⟩ := Star.endpoints hg
  have mem : s(x,z) ∈ U := by
    by_contra h
    exact hgu (mem_sdiff.mpr ⟨by rw [←board_univ];simp [hxz],h⟩)
  have high : 4*a < mass a y s(x,z) := by
    rw [mass_pair hxz]
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hz).2
    unfold weight
    linarith [le_max_left (3*a+y x) 0,le_max_left (3*a+y z) 0]
  obtain ⟨e,he,best⟩ := exists_max_image U (mass a y) ⟨_,mem⟩
  refine ⟨e,he,?_,best⟩
  have w := high.trans_le (best _ mem)
  have h := sub he
  rw [← board_univ] at h
  obtain ⟨v,_,u,_,hvu,rfl⟩ := Star.endpoints h
  rw [mass_pair hvu] at w
  have le (i : Fin n) : weight a (y i) < 4*a := by
    unfold weight
    exact max_lt (by linarith [low i]) (by linarith)
  intro j hj
  rcases Sym2.mem_iff.mp hj with eq | eq <;> rw [eq] <;> linarith [le v, le u]

end Degree
