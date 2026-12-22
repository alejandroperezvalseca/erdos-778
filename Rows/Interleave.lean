/- A defence with a budget for red moves outside an internal board.
No passes are permitted in this game. -/
import Rows.Layout

open Finset Star
namespace Rows
variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- At a red turn while an internal cell remains free, Red must spend a unit
of budget to take an external cell. Once the interior is exhausted the
ordinary, unrestricted game continues. Blue never has a move restriction. -/
inductive Defence (I : Finset E) : ℕ → Finset E → Bool → (Finset E → Prop) → Prop
  | finish {k U t Q} : Play false U t Q → Defence I k U t Q
  | blue {k U Q e} : e ∈ U → Defence I k (U.erase e) true Q → Defence I k U false Q
  | red {k U Q} : (∃ e ∈ U, e ∈ I) →
      (∀ e ∈ U, e ∈ I → Defence I k (U.erase e) false (fun A => Q (insert e A))) →
      (∀ e ∈ U, e ∉ I → 0 < k →
        Defence I (k-1) (U.erase e) false (fun A => Q (insert e A))) →
      Defence I k U true Q

variable {I U : Finset E} {t : Bool} {P Q : Finset E → Prop}
  {f : Bool × V → E} {X : Finset V} {k : ℕ}

/-- A record of a possible endgame after each sequence of closed columns.
The defender chooses the opposite cell when a column is opened early. -/
def Ready (f : Bool × V → E) (t : Bool) (X : Finset V) :
    ℕ → (Finset E → Prop) → Prop
  | 0, Q => Play false ((grid X).image f) t Q
  | k+1, Q => Play false ((grid X).image f) t Q ∧
      ∀ x ∈ X, ∀ i, Ready f t (X.erase x) k (fun A => Q (insert (f (i,x)) A))

private theorem Ready.stop (h : Ready f t X k Q) :
    Play false ((grid X).image f) t Q := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

def next (t : Bool) (n : ℕ) : Bool := if n % 2 = 0 then t else !t

private theorem next_erase {e : E} (he : e ∈ U) (t : Bool) :
    next (!t) (U.erase e).card = next t U.card := by
  have := card_erase_add_one he
  unfold next
  split_ifs <;> first | omega | simp_all

omit [DecidableEq V] in
private theorem inner_remove (sub : U ⊆ I) (sep : ∀ a, f a ∉ I) {e : E} (he : e ∈ U) :
    (U ∪ (grid X).image f).erase e = U.erase e ∪ (grid X).image f := by
  have hn : e ∉ (grid X).image f := by
    rintro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact sep _ (sub he)
  ext a
  by_cases ha : a = e
  · subst a; simp [hn]
  · simp [ha]

private theorem column_remove (hf : Function.Injective f) (sub : U ⊆ I)
    (sep : ∀ a, f a ∉ I) (i : Bool) (x : V) :
    ((U ∪ (grid X).image f).erase (f (i,x))).erase (f (!i,x)) =
      U ∪ (grid (X.erase x)).image f := by
  have erase (Y : Marks V) (a : Bool × V) :
      (U ∪ Y.image f).erase (f a) = U ∪ (Y.erase a).image f := by
    rw [image_erase hf]
    have hn : f a ∉ U := fun h => sep _ (sub h)
    ext z
    by_cases hz : z = f a
    · subst z; simp [hn]
    · simp [hz]
  have h : ((grid X).erase (i,x)).erase (!i,x) = grid (X.erase x) := by
    ext ⟨j,y⟩
    cases i <;> cases j <;> simp
  rw [erase,erase,h]

/-- Combine an internal strategy with all of its endgames. The counter k
is charged only for an intervention by Red before the internal game ends. -/
theorem interleave (hf : Function.Injective f) (sep : ∀ a, f a ∉ I)
    (sub : U ⊆ I) (h : Play false U t P)
    (post : ∀ A ⊆ U, P A → A.card = (U.card + t.toNat) / 2 →
        Ready f (next t U.card) X k (fun B => Q (A ∪ B))) :
    Defence I k (U ∪ (grid X).image f) t Q := by
  induction k using Nat.strong_induction_on generalizing U t P Q X with
  | h k outer =>
    induction h generalizing Q with
    | @done turn p hp =>
      apply Defence.finish
      have hw := (post ∅ (by simp) hp (by cases turn <;> simp)).stop
      simpa [next] using hw
    | @take A p e he child ih =>
      apply Defence.blue (e:=e) (mem_union_left _ he)
      rw [inner_remove sub sep he]
      apply ih ((erase_subset _ _).trans sub)
      intro a ha hp hc
      have hh := card_erase_add_one he
      have ht := next_erase he false
      rw [show next true (A.erase e).card = next false A.card from ht]
      exact post a (ha.trans (erase_subset _ _)) hp (by simp at hc ⊢; omega)
    | @attack A p ne steps ih =>
      obtain ⟨z,hz⟩ := ne
      apply Defence.red ⟨z,mem_union_left _ hz,sub hz⟩
      · intro e he hi
        have ha : e ∈ A := by
          rcases mem_union.mp he with h|h
          · exact h
          · obtain ⟨x,_,rfl⟩ := mem_image.mp h
            exact (sep _ hi).elim
        rw [inner_remove sub sep ha]
        apply ih e ha ((erase_subset _ _).trans sub)
        intro a hs hq hc
        have hn : e ∉ a := fun h => notMem_erase _ _ (hs h)
        have hh := card_erase_add_one ha
        have ht := next_erase ha true
        rw [show next false (A.erase e).card = next true A.card from ht]
        have w := post (insert e a) (insert_subset_iff.mpr ⟨ha,hs.trans (erase_subset _ _)⟩)
          hq (by rw [card_insert_of_notMem hn]; simp at hc ⊢; omega)
        simpa only [insert_union] using w
      · intro e he hi hk
        have ze := (mem_union.mp he).resolve_left (fun h => hi (sub h))
        obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp ze
        have hne : f (!i,x) ≠ f (i,x) := fun h => by
          have hh := hf h
          cases i <;> simp at hh
        apply Defence.blue (e:=f (!i,x))
          (mem_erase.mpr ⟨hne,mem_union_right _ (mem_image_of_mem f (by simpa using hx))⟩)
        rw [column_remove hf sub sep]
        apply outer (k-1) (by omega) sub (Play.attack ⟨z,hz⟩ steps)
        intro a hs hq hc
        have w := post a hs hq hc
        cases k with
        | zero => omega
        | succ k =>
          have hh := w.2 x (grid_mem.mp hx) i
          simpa only [Nat.succ_sub_one,union_insert] using hh
    | skip h => contradiction

end Rows
