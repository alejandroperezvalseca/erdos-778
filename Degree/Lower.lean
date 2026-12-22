/- The first player can force a positive discrepancy of order √n. -/
import Degree.Available

open Finset Erdos778 Star
noncomputable section
namespace Degree
variable {n : ℕ} {a : ℝ} {y : Fin n → ℝ} {U S : Edges (Fin n)} {e f : Sym2 (Fin n)}

def Reaches (a : ℝ) (y : Fin n → ℝ) (U S : Edges (Fin n)) : Prop :=
  ∃ i, a ≤ y i + score (U \ S) i - (score S i : ℝ)

theorem score_more (he : e ∉ U) (x : Fin n) :
    (score (insert e U) x : ℝ) = score U x + bit e x := by
  by_cases hx : x ∈ e <;> simp [bit,score,filter_insert,he,hx]

theorem advance (he : e ∈ U) (hf : f ∈ U.erase e) (hS : S ⊆ (U.erase e).erase f)
    (win : Reaches a (shift y e f) ((U.erase e).erase f) S) :
    Reaches a y U (insert f S) := by
  obtain ⟨i,hi⟩ := win
  have hn : f ∉ S := fun h => notMem_erase _ _ (hS h)
  have he' : e ∉ S := fun h => notMem_erase _ _ (mem_erase.mp (hS h)).2
  have hne := (mem_erase.mp hf).1
  have eq : U \ insert f S = insert e (((U.erase e).erase f) \ S) := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind
  have miss : e ∉ ((U.erase e).erase f) \ S := by simp
  refine ⟨i,?_⟩
  rw [eq,score_more miss,score_more hn]
  unfold shift at hi
  linarith

theorem keep (high : ∃ i, a ≤ y i) : Play false U false (Reaches a y U) := by
  induction U using Finset.strongInductionOn generalizing y with
  | _ U ih =>
    obtain ⟨i,hi⟩ := high
    by_cases ne : U.Nonempty
    · obtain ⟨e,he,best⟩ := exists_max_image U (fun e => bit e i) ne
      apply Play.take he
      by_cases cont : (U.erase e).Nonempty
      · apply Play.attack cont
        intro f hf
        have sub : (U.erase e).erase f ⊂ U :=
          lt_of_le_of_lt (erase_subset _ _) (erase_ssubset he)
        have pos : a ≤ shift y e f i := by
          unfold shift
          linarith [best f (mem_erase.mp hf).2]
        apply (ih _ sub (y:=shift y e f) ⟨i,pos⟩).weaken
        exact fun _ hS => advance he hf hS
      · rw [not_nonempty_iff_eq_empty.mp cont]
        apply Play.done
        refine ⟨i,?_⟩
        simp
        exact hi.trans (le_add_of_nonneg_right (by positivity))
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact Play.done ⟨i,by simpa using hi⟩

theorem small_energy (hn : 3 ≤ n) (ha : 0 < a) (low : ∀ i, y i < a) :
    energy a y < 16*n*a^2 := by
  have n0 : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have h (i : Fin n) : weight a (y i)^2 < (4*a)^2 := by
    have le : weight a (y i) < 4*a :=
      max_lt (by linarith [low i]) (by linarith)
    nlinarith [show 0 ≤ weight a (y i) from le_max_right _ _]
  have lt := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => h i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lt
  unfold energy
  linarith

theorem maintain (hn : 3 ≤ n) (ha : 0 < a)
    (target : 112*(n:ℝ)*a^2 ≤ (n:ℝ)^2-1)
    (sub : U ⊆ boardEdges n) (zero : ∑ i, y i = 0)
    (reserve : 9*(n:ℝ)*a^2 + (((boardEdges n).card : ℝ) - U.card)/2 ≤ energy a y) :
    Play false U false (Reaches a y U) := by
  induction U using Finset.strongInductionOn generalizing y with
  | _ U ih =>
    by_cases hi : ∃ i, a ≤ y i
    · exact keep hi
    push Not at hi
    have few : 8 * (((boardEdges n).card : ℝ) - U.card) < (n:ℝ)^2-1 := by
      linarith [small_energy hn ha hi]
    have two := enough hn few
    obtain ⟨e,he,live,best⟩ := available hn ha zero hi sub few
    apply Play.take he
    have n1 : (U.erase e).card + 1 = U.card := card_erase_add_one he
    apply Play.attack (card_pos.mp (by omega))
    intro f hf
    have n2 : ((U.erase e).erase f).card + 2 = U.card := by
      have := card_erase_add_one hf
      omega
    have n2' : (((U.erase e).erase f).card : ℝ) + 2 = U.card := by exact_mod_cast n2
    have lt : (U.erase e).erase f ⊂ U := lt_of_le_of_lt (erase_subset _ _) (erase_ssubset he)
    have h := mem_erase.mp hf
    have go := growth (sub he) h.1 live (best f h.2)
    have sm : ∑ i, shift y e f i = 0 := (shift_sum (sub he) (sub h.2)).trans zero
    have inside : (U.erase e).erase f ⊆ boardEdges n :=
      (erase_subset _ _).trans ((erase_subset _ _).trans sub)
    apply (ih _ lt inside sm (by linarith)).weaken
    exact fun _ hS => advance he hf hS

/-- On the complete board, with no passes, the player who starts can
force this lower bound on own degree minus opponent degree. -/
theorem first (hn : 3 ≤ n) (ha : 0 < a) (target : 112*(n:ℝ)*a^2 ≤ (n:ℝ)^2-1) :
    Play false (boardEdges n) false
      (fun S => ∃ i, a ≤ (score (boardEdges n \ S) i : ℝ) - score S i) := by
  have start : 9*(n:ℝ)*a^2 + (((boardEdges n).card : ℝ) - (boardEdges n).card)/2 ≤
      energy a (fun _ : Fin n => 0) := by
    simp [energy,weight,max_eq_left (show 0 ≤ 3*a by linarith)]
    nlinarith
  apply (maintain hn ha target (Subset.refl _) (by simp) start).weaken
  intro S _ hs
  simpa [Reaches] using hs

end Degree
