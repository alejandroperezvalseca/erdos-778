/-
Determinacy and the option of reversing the last two moves. The objective P
is a guarantee made by the player who moves second, evaluated on the other
player's set. The alternative set in the conclusion need only satisfy P.
-/
import Star.Copy

open Finset
namespace Star.Play

variable {E : Type*} [DecidableEq E] {U : Finset E} {t : Bool} {P Q : Finset E → Prop}

theorem response (ne : U.Nonempty) (h : Play false U false P) :
    ∃ x ∈ U, Play false (U.erase x) true P := by
  cases h with
  | done => simp at ne
  | take hx ht => exact ⟨_,hx,ht⟩
  | skip h => contradiction

theorem inquire (h : Play false U true P) {x : E} (hx : x ∈ U) :
    Play false (U.erase x) false (fun A => P (insert x A)) := by
  cases h with
  | done => simp at hx
  | attack _ next => exact next x hx

theorem counter (lose : ¬Play false U t P)
    (win : ∀ A B, A ∪ B = U → Disjoint A B → ¬P A → Q B) :
    Play false U (!t) Q := by
  induction U using Finset.strongInductionOn generalizing t P Q with
  | _ U ih =>
    by_cases ne : U.Nonempty
    · cases t with
      | false =>
        apply attack ne
        intro x hx
        refine ih _ (erase_ssubset hx) (show ¬ Play false (U.erase x) true P from
          fun h => lose (take hx h)) ?_
        intro A B he hd hn
        have h : x ∉ A := by
          intro h
          have j : x ∈ A ∪ B := mem_union_left _ h
          rw [he] at j
          exact notMem_erase _ _ j
        exact win A (insert x B) (by rw [union_insert, he, insert_erase hx])
          (disjoint_insert_right.mpr ⟨h,hd⟩) hn
      | true =>
        have bad : ¬∀ x ∈ U, Play false (U.erase x) false (fun A => P (insert x A)) :=
          fun h => lose (attack ne h)
        push Not at bad
        obtain ⟨x,hx,h⟩ := bad
        apply take hx
        apply ih _ (erase_ssubset hx) h
        intro A B he hd hn
        have hy : x ∉ B := by
          intro h'
          have j : x ∈ A ∪ B := mem_union_right _ h'
          rw [he] at j
          exact notMem_erase _ _ j
        exact win (insert x A) B (by rw [insert_union, he, insert_erase hx])
          (disjoint_insert_left.mpr ⟨hy,hd⟩) hn
    · have eq := not_nonempty_iff_eq_empty.mp ne
      subst U
      exact done (win ∅ ∅ (by simp) (by simp) (fun h => lose (done h)))

/-- The order can be reversed on the last pair against the same second
player's strategy. With an odd number of cells we record the extra move. -/
theorem duel_exchange (ne : U.Nonempty)
    (h : Play false U true P) (k : Play false U false Q) :
    ∃ A B, A ∪ B = U ∧ Disjoint A B ∧ P A ∧ Q B ∧
      (A.card = B.card + 1 ∨ ∃ x ∈ A, ∃ y ∈ B, P (insert y (A.erase x))) := by
  induction U using Finset.strongInductionOn generalizing P Q with
  | _ U ih =>
    cases h with
    | done => simp at ne
    | attack _ step =>
      cases k with
      | done => simp at ne
      | skip h => contradiction
      | @take _ _ x hx tail =>
        have next := step x hx
        by_cases hx' : (U.erase x).Nonempty
        · obtain ⟨y,hy,tail'⟩ := response hx' next
          have hy' := (mem_erase.mp hy)
          have ht := inquire tail hy
          by_cases hxy : ((U.erase x).erase y).Nonempty
          · have sub : (U.erase x).erase y ⊂ U :=
              lt_of_le_of_lt (erase_subset _ _) (erase_ssubset hx)
            obtain ⟨A,B,he,hd,hp,hq,hend⟩ := ih _ sub hxy tail' ht
            have ha : x ∉ A ∪ B := by rw [he]; simp
            have hb : y ∉ A ∪ B := by rw [he]; simp
            simp only [mem_union, not_or] at ha hb
            have hu : insert x A ∪ insert y B = U := by
              rw [insert_union,union_insert,he,insert_erase hy,insert_erase hx]
            have hdis : Disjoint (insert x A) (insert y B) :=
              disjoint_insert_left.mpr ⟨by simp [Ne.symm hy'.1,ha.2],
                disjoint_insert_right.mpr ⟨hb.1,hd⟩⟩
            refine ⟨_,_,hu,hdis,hp,hq,?_⟩
            rcases hend with hsize | ⟨a,ha',b,hb',hs⟩
            · left
              rw [card_insert_of_notMem ha.1,card_insert_of_notMem hb.2,hsize]
            · right
              refine ⟨a,mem_insert_of_mem ha',b,mem_insert_of_mem hb',?_⟩
              have hax : a ≠ x := by rintro rfl; exact ha.1 ha'
              rw [erase_insert_of_ne (Ne.symm hax),insert_comm b x]
              exact hs
          · have e := not_nonempty_iff_eq_empty.mp hxy
            have eu : U.erase x = {y} := by rw [←insert_erase hy,e,insert_empty_eq]
            have u : U = {x,y} := by rw [←insert_erase hx,eu]
            have hq := ht.one_result
            have hp := tail'.one_result
            simp [e] at hq hp
            have hs' : P {y} := by
              have eq : U.erase y = {x} := by rw [u,erase_insert_of_ne (Ne.symm hy'.1)]; simp
              have tt := step y hy'.2
              rw [eq] at tt
              obtain ⟨w,hw,tw⟩ := response (singleton_nonempty x) tt
              obtain rfl := mem_singleton.mp hw
              simpa using tw.one_result
            exact ⟨{x},{y},by simp [u],by simp [Ne.symm hy'.1],hp,hq,
              Or.inr ⟨x,by simp,y,by simp,by simpa using hs'⟩⟩
        · have e := not_nonempty_iff_eq_empty.mp hx'
          have u : U = {x} := by rw [←insert_erase hx,e,insert_empty_eq]
          exact ⟨{x},∅,by simp [u],by simp,by simpa [e] using next.one_result,
            by simpa [e] using tail.one_result, Or.inl (by simp)⟩

end Star.Play
