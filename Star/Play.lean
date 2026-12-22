/-
A finite game on a set of cells. The defender controls the set of cells
that the other player will be able to take. Only the defender may pass,
and then only in the auxiliary version of the game.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

open Finset
namespace Star
variable {E : Type*} [DecidableEq E]

/-- With the indicated cells still available, the defender can force the
    attacker's final set to satisfy P. The flag t is true on the attacker's turn. -/
inductive Play (passes : Bool) : Finset E → Bool → (Finset E → Prop) → Prop
  | done {t P} : P ∅ → Play passes ∅ t P
  | attack {U P} : U.Nonempty →
      (∀ x ∈ U, Play passes (U.erase x) false (fun A => P (insert x A))) →
      Play passes U true P
  | take {U P x} : x ∈ U → Play passes (U.erase x) true P → Play passes U false P
  | skip {U P} : passes = true → Play passes U true P → Play passes U false P

namespace Play
variable {U V : Finset E} {t u b : Bool} {P Q R : Finset E → Prop}

theorem weaken (h : Play b U t P) (f : ∀ s ⊆ U, P s → Q s) : Play b U t Q := by
  induction h generalizing Q with
  | done hp => exact done (f ∅ (by simp) hp)
  | @attack A p ne steps ih =>
    apply attack ne
    intro x hx
    apply ih x hx
    intro s hs hp
    exact f _ (insert_subset_iff.mpr ⟨hx, hs.trans (erase_subset _ _)⟩) hp
  | take hx _ ih =>
    exact take hx (ih fun s hs hp => f s (hs.trans (erase_subset _ _)) hp)
  | skip hb _ ih => exact skip hb (ih f)

theorem one_result (h : Play b U t P) : ∃ s ⊆ U, P s := by
  induction h with
  | done hp => exact ⟨∅, by simp, hp⟩
  | attack ne _ ih =>
    obtain ⟨x,hx⟩ := ne
    obtain ⟨s,hs,hp⟩ := ih x hx
    exact ⟨insert x s, insert_subset_iff.mpr ⟨hx,hs.trans (erase_subset _ _)⟩,hp⟩
  | take _ _ ih =>
    obtain ⟨s,hs,hp⟩ := ih
    exact ⟨s,hs.trans (erase_subset _ _),hp⟩
  | skip _ _ ih => exact ih

/-- Deleting moves available to the attacker and removing the defender's
    permission to pass are harmless for a downward closed objective. -/
theorem normalize (h : Play b U t P)
    (down : ∀ A B, A ⊆ B → P B → P A) (sub : V ⊆ U) : Play false V t P := by
  induction h generalizing V with
  | done hp =>
    have : V = ∅ := by simpa using sub
    subst V
    exact done hp
  | @attack A p ne steps ih =>
    by_cases hV : V.Nonempty
    · apply attack hV
      intro x hx
      exact ih x (sub hx) (fun _ _ h' => down _ _ (insert_subset_insert x h'))
        (erase_subset_erase x sub)
    · rw [not_nonempty_iff_eq_empty.mp hV]
      obtain ⟨x,hx⟩ := ne
      obtain ⟨s,_,hp⟩ := (steps x hx).one_result
      exact done (down _ _ (empty_subset _) hp)
  | @take A p x hx step ih =>
    by_cases hV : V.Nonempty
    · by_cases hv : x ∈ V
      · exact take hv (ih down (erase_subset_erase x sub))
      · obtain ⟨y,hy⟩ := hV
        refine take hy (ih down ?_)
        intro z hz
        have h := (erase_subset _ _) hz
        exact mem_erase.mpr ⟨by rintro rfl; exact hv h,sub h⟩
    · rw [not_nonempty_iff_eq_empty.mp hV]
      obtain ⟨s,_,hp⟩ := step.one_result
      exact done (down _ _ (empty_subset _) hp)
  | skip _ step ih =>
    by_cases hV : V.Nonempty
    · obtain ⟨x,hx⟩ := hV
      exact take hx (ih down ((erase_subset x V).trans sub))
    · rw [not_nonempty_iff_eq_empty.mp hV]
      obtain ⟨s,_,hp⟩ := step.one_result
      exact done (down _ _ (empty_subset _) hp)

/-- Relabel the board using an injection. -/
theorem rename {D : Type*} [DecidableEq D] {f : E → D} (hf : Function.Injective f)
    (h : Play b U t P) {S : Finset D → Prop} (lift : ∀ A ⊆ U, P A → S (A.image f)) :
    Play b (U.image f) t S := by
  induction h generalizing S with
  | done hp =>
    rw [image_empty]
    exact done (by simpa using lift ∅ (by simp) hp)
  | @attack A p ne steps ih =>
    apply attack (ne.image _)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [← image_erase hf]
    apply ih x hx
    intro s hs hp
    simpa only [image_insert] using
      lift (insert x s) (insert_subset_iff.mpr ⟨hx,hs.trans (erase_subset _ _)⟩) hp
  | take hx step ih =>
    apply take (mem_image_of_mem f hx)
    rw [← image_erase hf]
    exact ih fun _ hs => lift _ (hs.trans (erase_subset _ _))
  | skip hp _ ih => exact skip hp (ih lift)

/-- Run the strategies of two players against one another. -/
theorem duel (h : Play false U t P) (k : Play false U u Q) (ht : t ≠ u) :
    ∃ A B, A ∪ B = U ∧ Disjoint A B ∧ P A ∧ Q B := by
  induction h generalizing Q u with
  | done hp =>
    obtain ⟨s,hs,hq⟩ := k.one_result
    have : s = ∅ := by simpa using hs
    subst s
    exact ⟨∅,∅,by simp,by simp,hp,hq⟩
  | @attack A p ne steps ih =>
    cases k with
    | done => simp at ne
    | attack => exact False.elim (ht rfl)
    | @take _ _ x hx step =>
      obtain ⟨a,b,he,hd,hp,hq⟩ := ih x hx step (by decide)
      have hn : x ∉ b := by
        intro hb
        have h' : x ∈ a ∪ b := mem_union_right _ hb
        rw [he] at h'
        exact notMem_erase _ _ h'
      exact ⟨insert x a,b, by rw [insert_union,he,insert_erase hx],
        disjoint_insert_left.mpr ⟨hn,hd⟩,hp,hq⟩
    | skip h => contradiction
  | @take A p x hx step ih =>
    cases k with
    | done => simp at hx
    | take => exact False.elim (ht rfl)
    | attack _ g =>
      obtain ⟨a,b,he,hd,hp,hq⟩ := ih (g x hx) (by decide)
      have hn : x ∉ a := by
        intro ha
        have h' : x ∈ a ∪ b := mem_union_left _ ha
        rw [he] at h'
        exact notMem_erase _ _ h'
      exact ⟨a,insert x b,by rw [union_insert,he,insert_erase hx],
        disjoint_insert_right.mpr ⟨hn,hd⟩,hp,hq⟩
    | skip h => contradiction
  | skip h => contradiction

/-- Combine two disjoint boards. The defender can start on the first board
    if requested. Otherwise the attacker chooses where to play next. -/
theorem merge (h : Play true U t P) (k : Play true V u Q)
    (hd : Disjoint U V) (ht : t = true ∨ u = true)
    (combine : ∀ a b, P a → Q b → R (a ∪ b)) :
    Play true (U ∪ V) (t && u) R := by
  induction h generalizing V u Q R with
  | @done t P hp =>
    rw [empty_union]
    have w : Play true V u R := k.weaken (fun s _ hs => by
      simpa only [empty_union] using combine ∅ s hp hs)
    cases t with
    | true => exact w
    | false =>
      obtain rfl := ht.resolve_left (by decide)
      exact skip rfl w
  | @attack A p ne steps ih =>
    induction k generalizing R with
    | @done u Q hq =>
      rw [union_empty]
      have w : Play true A true R := (attack ne steps).weaken (fun s _ hs => by
        simpa only [union_empty] using combine s ∅ hs hq)
      cases u with
      | true => exact w
      | false => exact skip rfl w
    | @attack B q ne' steps' ih' =>
      apply attack (ne.mono subset_union_left)
      intro x hx
      rw [erase_union_distrib]
      rcases mem_union.mp hx with ha | hb
      · rw [erase_eq_of_notMem (disjoint_left.mp hd ha)]
        apply ih x ha (attack ne' steps') (hd.mono_left (erase_subset _ _)) (Or.inr rfl)
        intro a b hp hq
        rw [← insert_union]
        exact combine _ _ hp hq
      · rw [erase_eq_of_notMem (disjoint_right.mp hd hb)]
        apply ih' x hb (hd.mono_right (erase_subset _ _)) (Or.inl rfl)
        intro a b hp hq
        rw [← union_insert]
        exact combine _ _ hp hq
    | @take B q x hx _ ih' =>
      apply take (mem_union_right A hx)
      rw [erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp hd hx)]
      exact ih' (hd.mono_right (erase_subset _ _)) (Or.inl rfl) combine
    | skip _ step ih' =>
      exact skip rfl (ih' hd (Or.inl rfl) combine)
  | @take A p x hx _ ih =>
    obtain rfl := ht.resolve_left (by decide)
    apply take (mem_union_left V hx)
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hd hx)]
    exact ih k (hd.mono_left (erase_subset _ _)) (Or.inl rfl) combine
  | skip _ step ih =>
    obtain rfl := ht.resolve_left (by decide)
    exact skip rfl (ih k hd (Or.inl rfl) combine)

/-- On an isolated group of cells, the defender can limit the attacker to
    half of the group rounded up. -/
theorem half (F : Finset E) :
    Play true F true (fun s => s ⊆ F ∧ 2 * s.card ≤ F.card + 1) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases ne : F.Nonempty
    · apply attack ne
      intro x hx
      by_cases ne' : (F.erase x).Nonempty
      · obtain ⟨y,hy⟩ := ne'
        apply take hy
        have h1 := card_erase_of_mem hx
        have h2 := card_erase_of_mem hy
        have sub := (erase_subset y (F.erase x)).trans (erase_subset x F)
        have hlt : (F.erase x).erase y ⊂ F :=
          lt_of_le_of_lt (erase_subset _ _) (erase_ssubset hx)
        apply (ih _ hlt).weaken
        rintro s hs ⟨_,hc⟩
        refine ⟨insert_subset_iff.mpr ⟨hx,hs.trans sub⟩,?_⟩
        have hcard := card_insert_le x s
        have hm := card_pos.mpr (show (F.erase x).Nonempty from ⟨y,hy⟩)
        omega
      · rw [not_nonempty_iff_eq_empty.mp ne']
        apply done
        simp only [insert_empty_eq, singleton_subset_iff, hx, card_singleton, true_and]
        have := card_pos.mpr ne
        omega
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact done (by simp)

end Play
end Star
