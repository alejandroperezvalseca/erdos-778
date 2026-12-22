/- The ordinary record just before the next attack. -/
import Centers.Ordinary

open Finset Erdos778 Star Degree
noncomputable section
namespace Centers.Record

variable {n j k : ℕ} {d L : ℝ} {a : Record n} {U V : Edges (Fin n)}
    {e f : Sym2 (Fin n)}

structure Ready (d L : ℝ) (j : ℕ) (U : Edges (Fin n)) (a : Record n) : Prop where
  stable : Stable d L j U a
  next : ∀ f ∈ ordinary (active d a) U,
    Stable d L (j+1) (U.erase f) (change d a (bit f))

theorem init (d : ℕ) (hd : 0 < d) (hL : 1 ≤ L) (sub : U ⊆ boardEdges n) :
    Ready d L 0 U (blank n) := by
  have hc : 0 ≤ (d:ℝ)/L := div_nonneg (by positivity) (by linarith)
  constructor
  · refine ⟨blank_legal d n,?_,Good.zero hc (live_card _),fun _ => bound_nn hc _⟩
    simp [blank,bank]
  · intro f hf
    exact seed d hd hL (sub (mem_ord.mp hf).1) _

theorem Ready.shrink (hL : 1 ≤ L) (h : Ready d L j U a) (jk : j ≤ k) (sub : V ⊆ U) :
    Ready d L k V a := by
  refine ⟨h.stable.mono hL jk sub,?_⟩
  intro f hf
  exact (h.next f (ord_sub (Subset.refl _) sub hf)).mono hL
    (Nat.succ_le_succ jk) (erase_subset_erase _ sub)

theorem Stable.reply (hL : 1 ≤ L) (h : Stable d L j U a) (e : Sym2 (Fin n)) :
    Stable d L j (U.erase e) (change d a (fun i => -bit e i)) := by
  let b := change d a (fun i => -bit e i)
  have nn (i : Fin n) : 0 ≤ bit e i := by unfold bit; split <;> norm_num
  have ht (i : Fin n) : b.t i ≤ a.t i := by
    dsimp only [b,change,outChange]
    split <;> linarith [nn i]
  have hu (i : Fin n) : b.u i ≤ a.u i := by
    dsimp only [b,change,rowChange]
    split <;> linarith [nn i]
  refine ⟨h.ok.change (minus_step e),le_trans ?_ h.energy,
    h.av.restrict ?_ (fun i _ => hu i),fun i => (hu i).trans (h.cap i)⟩
  · unfold bank
    refine sum_le_sum (fun i _ => add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    · exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (ht i) le_rfl) _
    · exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (hu i) le_rfl) _
  · unfold rows
    rw [active_reply h.ok]
    exact live_sub (ord_sub (Subset.refl _) (erase_subset _ _))

theorem Stable.prepare (hd : 0 < d) (hL : 1 ≤ L)
    (sub : U ⊆ boardEdges n) (h : Stable d L j U a)
    (he : e ∈ ordinary (active d a) U)
    (best : ∀ g ∈ ordinary (active d a) U,
      cost (ordLoad (active d a) L a.t a.u) g ≤ cost (ordLoad (active d a) L a.t a.u) e) :
    Ready d L j (U.erase e) (change d a (fun i => -bit e i)) := by
  refine ⟨h.reply hL e,?_⟩
  intro f hf
  rw [active_reply h.ok] at hf
  exact h.pair_step hd hL sub he (ord_sub (Subset.refl _) (erase_subset _ _) hf)
    best ((erase_subset _ _).trans (erase_subset _ _))

end Centers.Record

namespace Centers.Record
variable {n j : ℕ} {d L : ℝ} {a : Record n} {U : Edges (Fin n)}

theorem Stable.respond (hd : 0 < d) (hL : 1 ≤ L) (sub : U ⊆ boardEdges n)
    (h : Stable d L j U a) (ne : U.Nonempty) :
    ∃ e ∈ U, ∃ b : Record n, active d b = active d a ∧
      Ready d L j (U.erase e) b ∧ ∀ i, a.t i + a.u i - bit e i ≤ b.t i + b.u i := by
  by_cases hn : (ordinary (active d a) U).Nonempty
  · obtain ⟨e,he,best⟩ := exists_max_image _
      (cost (ordLoad (active d a) L a.t a.u)) hn
    refine ⟨e,(mem_ord.mp he).1,_,active_reply h.ok e,
      h.prepare hd hL sub he best,?_⟩
    intro i
    rw [score_change,sub_eq_add_neg]
  · obtain ⟨e,he⟩ := ne
    refine ⟨e,he,a,rfl,⟨h.mono hL le_rfl (erase_subset _ _),?_⟩,?_⟩
    · intro f hf
      exact False.elim (hn ⟨f,ord_sub (Subset.refl _) (erase_subset _ _) hf⟩)
    · intro i
      exact sub_le_self _ (by unfold bit; split <;> norm_num)

end Centers.Record
