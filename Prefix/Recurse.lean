/- Induction on the number of moves left. Residual attacks are counted
   by the sizes of both monotone activation sets. -/
import Prefix.Frame

open Finset Erdos778 Star Degree Centers
noncomputable section
namespace PrefixGame

variable {n j T S : ℕ} {a b : Record n} {U V D : Edges (Fin n)} {B d L : ℝ}
    {x z : Fin n → ℝ} {e f : Sym2 (Fin n)}

theorem Frame.forward (h : Frame d L B S j U D x z a b)
    (hd : 0 < d) (hL : 1 ≤ L) (sub : U ⊆ boardEdges n)
    (hf : f ∈ U) (p : ¬clear (Record.active d a) f) (q : ¬reg (Record.active d b) f)
    (jt : j ≤ T) (bound : 8*(L+1)*(T:ℝ)^2 ≤ (S:ℝ)*d^4) :
    Step d L B S j U x f := by
  have inside := insert_subset_iff.mpr ⟨in_pool (sub hf) p q,h.sub⟩
  have fit := reserve hd hL bound jt h.first.stable h.second.stable inside
  have fresh := disjoint_right.mp h.past hf
  rw [card_insert_of_notMem fresh] at fit
  have gap : S-D.card = (S-(insert f D).card) + 1 := by
    rw [card_insert_of_notMem fresh]; omega
  have game := h.rest
  rw [gap,Safe] at game
  obtain ⟨le,k⟩ := game U (Subset.refl _) f hf
  constructor
  · intro i
    unfold total
    linarith only [h.over i,le i,h.first.stable.ok.le i,
      h.second.stable.ok.le i,h.second.stable.cap i]
  · intro ne
    obtain ⟨e,he,r⟩ := k ne
    have del := (erase_subset e (U.erase f)).trans (erase_subset f U)
    refine ⟨e,he,insert f D,shift z f e,a,b,
      h.first.shrink le_rfl (Nat.le_succ _) del,h.second.shrink hL (Nat.le_succ _) del,
      inside,?_,r,?_,?_⟩
    · apply disjoint_left.mpr
      intro g h1 h2
      rcases mem_insert.mp h1 with eq|inD
      · subst g
        exact (mem_erase.mp ((erase_subset _ _) h2)).1 rfl
      · exact disjoint_left.mp h.past inD (del h2)
    · intro i
      unfold shift
      exact (sub_le_self _ (show 0 ≤ bit e i by unfold bit; split <;> norm_num)).trans (le i)
    · intro i
      unfold shift
      linarith only [h.over i]

theorem Frame.step (h : Frame d L B S j U D x z a b)
    (hd : 0 < d) (hL : 1 ≤ L) (sub : U ⊆ boardEdges n)
    (hf : f ∈ U) (jt : j ≤ T) (bound : 8*(L+1)*(T:ℝ)^2 ≤ (S:ℝ)*d^4) :
    Step d L B S j U x f := by
  by_cases p : clear (Record.active d a) f
  · exact h.pure hd hL sub hf p
  by_cases q : reg (Record.active d b) f
  · exact h.cross hd hL sub hf q
  exact h.forward hd hL sub hf p q jt bound

theorem Frame.safe (h : Frame d L B S j U D x z a b)
    (hd : 0 < d) (hL : 1 ≤ L) (sub : U ⊆ boardEdges n)
    (bound : 8*(L+1)*(T:ℝ)^2 ≤ (S:ℝ)*d^4)
    (fuel : ℕ) (time : j+fuel ≤ T) : Safe (total d L B n) fuel U x := by
  induction fuel generalizing U D j x z a b with
  | zero => trivial
  | succ k ih =>
    rw [Safe]
    intro V hv f hf
    obtain ⟨le,next⟩ := (h.restrict hL hv).step hd hL (hv.trans sub) hf (by omega) bound
    refine ⟨le,fun hn => ?_⟩
    obtain ⟨e,he,D',z',a',b',r⟩ := next hn
    refine ⟨e,he,ih r ?_ (by omega)⟩
    exact (erase_subset _ _).trans ((erase_subset _ _).trans (hv.trans sub))

/-- The reduction can be repeated on the same board. -/
theorem recurse {k : ℕ} (hk : 0 < k) (hL : 1 ≤ L) (nn : 0 ≤ B)
    (bound : 8*(L+1)*(T:ℝ)^2 ≤ (S:ℝ)*(k:ℝ)^4)
    (sub : U ⊆ boardEdges n) (small : Safe B S U (fun _ => 0))
    (init : ∀ i, x i ≤ 0) : Safe (total k L B n) T U x := by
  have h : Frame k L B S 0 U ∅ x (fun _ => 0) (Record.blank n) (Record.blank n) := by
    refine ⟨Record.init k hk le_rfl sub,Record.init k hk hL sub,empty_subset _,by simp,
      by simpa using small,fun _ => nn,?_⟩
    intro i
    simpa [Record.blank] using init i
  exact h.safe (by exact_mod_cast hk) hL sub bound T (by omega)

end PrefixGame
