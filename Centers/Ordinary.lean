/- The ordinary part of the strategy is closed under one more
   reply and attack. Skipped rounds may only delete edges. -/
import Centers.Record

open Finset Erdos778 Star Degree
noncomputable section
namespace Centers

variable {n : ℕ} {e f : Sym2 (Fin n)} {R S : Finset (Fin n)}
    {U V : Edges (Fin n)} {L d : ℝ} {a : Record n} {j : ℕ}

theorem mem_ord : e ∈ ordinary R U ↔ e ∈ U ∧ reg R e := by
  classical
  exact mem_filter

theorem ord_sub (hrs : R ⊆ S) (h : V ⊆ U) : ordinary S V ⊆ ordinary R U := by
  intro g hg
  obtain ⟨hg,x,hx,hn⟩ := mem_ord.mp hg
  exact mem_ord.mpr ⟨h hg,x,hx,fun hi => hn (hrs hi)⟩

theorem live_sub (h : V ⊆ U) : live R V ⊆ live R U := by
  intro i hi
  obtain ⟨hr,g,hg,hx⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hr,g,h hg,hx⟩

theorem bound_nn (hc : 0 ≤ d) (n : ℕ) : 0 ≤ bound d n 1 := by
  unfold bound
  have sm : 0 ≤ harm n - harm (1-1) := sub_nonneg.mpr (harm_mono (by omega))
  positivity

namespace Record

def rows (d : ℝ) (U : Edges (Fin n)) (a : Record n) :=
  live (active d a) (ordinary (active d a) U)

structure Stable (d L : ℝ) (j : ℕ) (U : Edges (Fin n)) (a : Record n) : Prop where
  ok : legal d a
  energy : bank L a.t a.u ≤ 2*(L+1)*j
  av : Good (d/L) n (rows d U a) a.u
  cap : ∀ i, a.u i ≤ bound (d/L) n 1

theorem Stable.mono (hL : 1 ≤ L) (h : Stable d L j U a) {k : ℕ}
    (jk : j ≤ k) (sub : V ⊆ U) : Stable d L k V a := by
  refine ⟨h.ok,h.energy.trans ?_,h.av.restrict ?_ (fun _ _ => le_rfl),h.cap⟩
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr jk) (by linarith)
  · exact live_sub (ord_sub (Subset.refl _) sub)

theorem Stable.count (hd : 0 < d) (hL : 1 ≤ L) (h : Stable d L j U a) :
    ((active d a).card : ℝ) * d^2 ≤ 2*(L+1)*j :=
  (active_cost hd (by linarith : 0 ≤ L) a).trans h.energy

theorem seed (d : ℕ) (hd : 0 < d) (hL : 1 ≤ L)
    (hf : f ∈ boardEdges n) (U : Edges (Fin n)) :
    Stable d L 1 U (change d (blank n) (bit f)) := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have hc : 0 ≤ (d:ℝ)/L := div_nonneg d0.le (by linarith)
  have eu : (change d (blank n) (bit f)).u = fun _ => 0 := by
    funext i
    simp [change,d0.ne,rowChange,blank]
  have et : (change d (blank n) (bit f)).t = bit f := by
    funext i
    simp [change,d0.ne,outChange,blank]
  refine ⟨(blank_legal d n).change (bit_step _),?_,?_,?_⟩
  · rw [eu,et,bank]
    have each (i : Fin n) : max (bit f i) 0 ^ 2 + L * max (0:ℝ) 0 ^ 2 = bit f i := by
      by_cases hi : i ∈ f <;> simp [bit,hi]
    simp_rw [each,endpoints hf]
    push_cast
    linarith
  · rw [eu]
    exact Good.zero hc (live_card _)
  · rw [eu]
    exact fun _ => bound_nn hc _

theorem Stable.pair_step (hd : 0 < d) (hL : 1 ≤ L)
    (sub : U ⊆ boardEdges n) (h : Stable d L j U a)
    (he : e ∈ ordinary (active d a) U) (hf : f ∈ ordinary (active d a) U)
    (best : ∀ g ∈ ordinary (active d a) U,
      cost (ordLoad (active d a) L a.t a.u) g ≤ cost (ordLoad (active d a) L a.t a.u) e)
    (subV : V ⊆ U) :
    Stable d L (j+1) V (change d (change d a (fun i => -bit e i)) (bit f)) := by
  have hp : 0 < L := by linarith
  have hc := div_nonneg hd.le hp.le
  let Z := active d a
  let A := ordinary Z U
  have ord : A ⊆ U := fun _ h => (mem_ord.mp h).1
  have hr : ∀ g ∈ A, reg Z g := fun _ h => (mem_ord.mp h).2
  have wx (i : Fin n) (_ : i ∉ Z) : 0 ≤ max (a.t i) 0 ∧ max (a.t i) 0 ≤ d :=
    ⟨le_max_right _ _,max_le (h.ok.le i) hd.le⟩
  have ok := (h.ok.change (minus_step e)).change (bit_step f)
  rw [pair h.ok] at ok ⊢
  let b := fun i => bit f i - bit e i
  have upd : Good (d/L) n (live Z A) (fun i => a.u i + bit f i - bit e i) :=
    row_decision hp hd.le (ord.trans sub) hr wx he hf best h.av
  have eq (i : Fin n) (hi : i ∈ Z) : (change d a b).u i = a.u i + bit f i - bit e i := by
    dsimp only [Z] at hi
    simp only [change,rowChange,ite_eq_left hi,b]
    ring
  have z0 (i : Fin n) (hi : i ∉ Z) : (change d a b).u i = 0 := by
    have hu := (h.ok i).2 (mt mem_active.mpr hi)
    dsimp only [Z] at hi
    simp only [change,rowChange,ite_eq_right hi,hu]
  refine ⟨ok,?_,?_,?_⟩
  · have step := bank_step hL (sub (ord he)) (hr _ he) (sub (ord hf)) (hr _ hf) (best f hf)
    apply le_trans step
    push_cast
    linarith [h.energy]
  · apply upd.extend hc (live_card _)
    intro i hi
    by_cases hz : i ∈ Z
    · obtain ⟨_,g,hg,hit⟩ := mem_filter.mp hi
      have ha : g ∈ A := ord_sub (active_le d a b) subV hg
      exact Or.inl ⟨mem_filter.mpr ⟨hz,g,ha,hit⟩,(eq i hz).le⟩
    · exact Or.inr (z0 i hz).le
  · intro i
    by_cases hz : i ∈ Z
    · rw [eq i hz]
      by_cases hit : i ∈ f
      · exact upd.single (mem_filter.mpr ⟨hz,f,hf,hit⟩)
      · have nn : 0 ≤ bit e i := by unfold bit; split <;> norm_num
        rw [show bit f i = 0 by simp [bit,hit]]
        linarith [h.cap i]
    · exact (z0 i hz).le.trans (bound_nn hc _)

end Record
end Centers
