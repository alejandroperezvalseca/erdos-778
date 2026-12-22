/- Rows are vertices in Z. A regular edge has at most one end in Z. -/
import Centers.Averages

open Finset Erdos778 Star Degree
noncomputable section
namespace Centers
variable {n : ℕ} {Z R T : Finset (Fin n)} {U : Edges (Fin n)}
    {C D L : ℝ} {e f : Sym2 (Fin n)} {w u : Fin n → ℝ}

def reg (Z : Finset (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ x ∈ e, x ∉ Z

open scoped Classical in
def ordinary (Z : Finset (Fin n)) (U : Edges (Fin n)) :=
  U.filter (reg Z)

def live (Z : Finset (Fin n)) (U : Edges (Fin n)) :=
  Z.filter (fun i => ∃ e ∈ U, i ∈ e)

def cost (w : Fin n → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  ∑ i, w i * bit e i

def loads (Z : Finset (Fin n)) (L : ℝ) (u w : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ Z then L * max (u i) 0 else w i

theorem cost_pair {i j : Fin n} (hne : i ≠ j) :
    cost w s(i,j) = w i + w j := by
  simp_rw [cost,bit_pair hne,mul_add,sum_add_distrib]
  simp

theorem reg_pair (he : e ∈ boardEdges n) (hr : reg Z e) :
    ∃ i j, j ∉ Z ∧ i ≠ j ∧ e = s(i,j) := by
  obtain ⟨j,hj,hZ⟩ := hr
  rw [← board_univ] at he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have ne := (mem_board.mp he).2.2
    rcases Sym2.mem_iff.mp hj with rfl | rfl
    · exact ⟨y,_,hZ,Ne.symm ne, Sym2.eq_swap⟩
    · exact ⟨x,_,hZ,ne,rfl⟩

theorem row_pair (he : e ∈ boardEdges n) (hr : reg Z e)
    {i : Fin n} (hz : i ∈ Z) (hi : i ∈ e) :
    ∃ j, j ∉ Z ∧ i ≠ j ∧ e = s(i,j) := by
  obtain ⟨x,j,hj,ne,rfl⟩ := reg_pair he hr
  rcases Sym2.mem_iff.mp hi with rfl|rfl
  · exact ⟨j,hj,ne,rfl⟩
  · contradiction

theorem row_bit (he : e ∈ boardEdges n) (hr : reg Z e) (hT : T ⊆ Z) :
    ∑ i ∈ T, bit e i ≤ 1 := by
  obtain ⟨x,j,hj,ne,rfl⟩ := reg_pair he hr
  have ho : j ∉ T := fun h => hj (hT h)
  simp_rw [bit_pair ne,sum_add_distrib]
  by_cases hx : x ∈ T <;> simp [hx,ho]

theorem row_bit_eq (he : e ∈ boardEdges n) (hr : reg Z e) (hT : T ⊆ Z)
    {i : Fin n} (hi : i ∈ T) (hit : i ∈ e) :
    ∑ j ∈ T, bit e j = 1 := by
  obtain ⟨j,hj,ne,rfl⟩ := row_pair he hr (hT hi) hit
  have ho : j ∉ T := fun h => hj (hT h)
  simp_rw [bit_pair ne,sum_add_distrib]
  simp [hi,ho]

theorem live_le (Z : Finset (Fin n)) (U : Edges (Fin n)) :
    live Z U ⊆ Z := filter_subset _ _

theorem live_card (S : Finset (Fin n)) : S.card ≤ n := by
  simpa using card_le_univ S


theorem row_compare (hL : 0 < L) (hD : 0 ≤ D)
    (sub : U ⊆ boardEdges n) (hr : ∀ g ∈ U, reg Z g)
    (bw : ∀ i ∉ Z, 0 ≤ w i ∧ w i ≤ D)
    (he : e ∈ U) (best : ∀ g ∈ U, cost (loads Z L u w) g ≤ cost (loads Z L u w) e)
    (hT : T ⊆ live Z U) (out : ∀ i ∈ T, i ∉ e) :
    (∀ i ∈ T, u i ≤ 2*(D/L)) ∨
    ∃ j ∈ live Z U, j ∉ T ∧ ∀ i ∈ T, u i ≤ u j+D/L := by
  have cmp (i : Fin n) (hi : i ∈ T) : L * u i ≤ cost (loads Z L u w) e := by
    obtain ⟨hz,g,hg,hit⟩ := mem_filter.mp (hT hi)
    obtain ⟨j,hj,hne,rfl⟩ := row_pair (sub hg) (hr _ hg) hz hit
    apply le_trans _ (best _ hg)
    rw [cost_pair hne]
    simp only [loads,ite_eq_left hz,ite_eq_right hj]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hL.le) (bw j hj).1
  by_cases lo : cost (loads Z L u w) e ≤ 2*D
  · left
    intro i hi
    rw [← mul_div_assoc,le_div_iff₀ hL,mul_comm]
    exact (cmp i hi).trans lo
  obtain ⟨i,j,hj,hne,rfl⟩ := reg_pair (sub he) (hr _ he)
  rw [cost_pair hne] at lo
  simp only [loads,ite_eq_right hj] at lo
  have hz : i ∈ Z := by
    by_contra hn
    rw [ite_eq_right hn] at lo
    linarith [(bw i hn).2,(bw j hj).2]
  rw [ite_eq_left hz] at lo
  have pos : 0 ≤ u i := by
    by_contra! h
    rw [max_eq_right h.le,mul_zero] at lo
    linarith [(bw j hj).2]
  right
  refine ⟨i,mem_filter.mpr ⟨hz,s(i,j),he,by simp⟩,
    fun h => out i h (by simp),?_⟩
  intro v hv
  have h := cmp v hv
  rw [cost_pair hne] at h
  simp only [loads,ite_eq_left hz,ite_eq_right hj,max_eq_left pos] at h
  rw [← sub_le_iff_le_add',le_div_iff₀ hL]
  linarith [(bw j hj).2]

theorem row_decision (hL : 0 < L) (hD : 0 ≤ D)
    (sub : U ⊆ boardEdges n) (hr : ∀ g ∈ U, reg Z g)
    (bw : ∀ i ∉ Z, 0 ≤ w i ∧ w i ≤ D) (he : e ∈ U) (hf : f ∈ U)
    (best : ∀ g ∈ U, cost (loads Z L u w) g ≤ cost (loads Z L u w) e)
    (good : Good (D/L) n (live Z U) u) :
    Good (D/L) n (live Z U) (fun i => u i + bit f i - bit e i) := by
  apply Good.round (div_nonneg hD hL.le) good (live_card _)
  · intro T hT
    have le := row_bit (sub hf) (hr f hf) (hT.trans (live_le Z U))
    have nn : 0 ≤ ∑ i ∈ T, bit e i := sum_nonneg fun i _ => by
      unfold bit
      split <;> norm_num
    rw [sum_sub_distrib,sum_add_distrib]
    linarith
  · intro T hT gain
    apply row_compare hL hD sub hr bw he best hT
    intro i hi hit
    have le := row_bit (sub hf) (hr f hf) (hT.trans (live_le Z U))
    have eq := row_bit_eq (sub he) (hr e he) (hT.trans (live_le Z U)) hi hit
    rw [sum_sub_distrib,sum_add_distrib] at gain
    linarith

end Centers
