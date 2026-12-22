/- Compose the two strategies on the actual graph without passes. -/
import Centers.Ready
import Centers.Limit

open Finset Erdos778 Star Degree
noncomputable section
namespace Centers

/-- Against all legal choices by P on U, Q can keep the upper bound
    immediately after each of P's next T moves. The initial advantage
    of P is x. Q must take an edge if one is available. -/
def Protect {n : ℕ} (limit : ℝ) :
    ℕ → Edges (Fin n) → (Fin n → ℝ) → Prop
  | 0,_,_ => True
  | T+1,U,x => ∀ f ∈ U, (∀ i, x i + bit f i ≤ limit) ∧
      ((U.erase f).Nonempty → ∃ e ∈ U.erase f,
        Protect limit T ((U.erase f).erase e) (shift x f e))

def ceiling (d L K η : ℝ) (n : ℕ) :=
  d + bound (d/L) n 1 + extra ⌊K⌋₊ η

variable {n j T : ℕ} {d L K η : ℝ} {a : Record n} {s : Special n}
    {U : Edges (Fin n)} {x : Fin n → ℝ}

structure Under (x : Fin n → ℝ) (a : Record n) (s : Special n) : Prop where
  le : ∀ i, x i ≤ a.t i + a.u i + s.net i

theorem Under.limit (hd : 0 < d) (hL : 1 ≤ L) (hη : 0 < η) (h1 : η < 1)
    (hk : 2*(L+1)*j ≤ K*d^2) (h : Under x a s) (ha : Record.Stable d L j U a)
    (hs : Special.Paid η (Record.active d a) U s) (i : Fin n) :
    x i ≤ ceiling d L K η n := by
  have hc : ((Record.active d a).card : ℝ) ≤ K :=
    le_of_mul_le_mul_right ((ha.count hd hL).trans hk) (by positivity)
  exact (h.le i).trans
    (add_le_add (add_le_add (ha.ok.le i) (ha.cap i)) (hs.limit hη h1 (Nat.cast_le.mpr (Nat.le_floor hc)) i))

private theorem internal {Z : Finset (Fin n)} {f : Sym2 (Fin n)}
    (hb : f ∈ boardEdges n) (hf : ¬ reg Z f) : f ∈ board Z := by
  rw [← board_univ] at hb
  obtain ⟨i,_,j,_,hne,rfl⟩ := Star.endpoints hb
  refine mem_board.mpr ⟨?_,?_,hne⟩
  · by_contra h
    exact hf ⟨i,by simp,h⟩
  · by_contra h
    exact hf ⟨j,by simp,h⟩

theorem protect (hd : 0 < d) (hL : 1 ≤ L) (hη : 0 < η) (h1 : η < 1)
    (fuel : ℕ) (hk : 2*(L+1)*(↑(j+fuel) : ℝ) ≤ K*d^2)
    (sub : U ⊆ boardEdges n)
    (ha : Record.Ready d L j U a) (hs : Special.Ready η (Record.active d a) U s)
    (hx : Under x a s) :
    Protect (ceiling d L K η n) fuel U x := by
  induction fuel generalizing j U x a s with
  | zero => trivial
  | succ fuel ih =>
    rw [Protect]
    intro f hf
    have hsub := (erase_subset f U).trans sub
    have htime : 2*(L+1)*(↑((j+1)+fuel) : ℝ) ≤ K*d^2 := by
      rwa [show j+1+fuel = j+fuel.succ by omega]
    have hnow : 2*(L+1)*(↑(j+1) : ℝ) ≤ K*d^2 :=
      le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ _))
        (by linarith)) htime
    by_cases hr : reg (Record.active d a) f
    · have hpost := ha.next f (mem_ord.mpr ⟨hf,hr⟩)
      have wait := (hs.shrink (erase_subset f U)).expand hη (Record.active_le d a (bit f))
      have post : Under (fun i => x i + bit f i) (Record.change d a (bit f)) s := by
        constructor
        intro i
        rw [Record.score_change]
        linarith only [hx.le i]
      refine ⟨post.limit hd hL hη h1 hnow hpost wait.toPaid,?_⟩
      intro ne
      obtain ⟨e,he,b,eq,hb,le⟩ := hpost.respond hd hL hsub ne
      refine ⟨e,he,ih htime ((erase_subset _ _).trans hsub) hb
        (s:=s) ?_ ?_⟩
      · rw [eq]
        exact wait.shrink (erase_subset _ _)
      · constructor
        intro i
        unfold shift
        linarith only [post.le i,le i]
    · have spec := internal (sub hf) hr
      have paid := hs.take hf spec
      have keep := ha.shrink hL (Nat.le_succ j) (erase_subset f U)
      have post : Under (fun i => x i + bit f i) a (s.attack f) := by
        constructor
        intro i
        rw [Special.attack_net (disjoint_right.mp hs.past hf)]
        linarith only [hx.le i]
      refine ⟨post.limit hd hL hη h1 hnow keep.stable paid,?_⟩
      intro ne
      obtain ⟨e,he,best⟩ := exists_max_image _
        (cost (Special.wt η (Record.active d a) (s.attack f))) ne
      refine ⟨e,he,ih htime ((erase_subset _ _).trans hsub)
        (keep.shrink hL le_rfl (erase_subset _ _)) (paid.respond hη h1 best) ?_⟩
      constructor
      intro i
      unfold shift
      linarith only [post.le i,Special.reply_net (Record.active d a) (s.attack f) e i]

end Centers
