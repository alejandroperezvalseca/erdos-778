/- Soundness of short strategy certificates. After a prescribed opening
   the opponent can acquire at most one edge from each pair. A fan
   additionally specifies the reply and a new pairing for every attack. -/
import Star.Gap.Code

open Finset
namespace Star.Gap

/-- All full transversals, with a possible last singleton given to the attacker. -/
def allPairs (P : Links → Bool) : Links → Bool
  | [] => P []
  | [a] => P [a]
  | a::b::L => allPairs (fun s => P (a::s) && P (b::s)) L

def realizes (P : Links → Bool) (A : Cells) : Prop :=
  ∃ L, P L = true ∧ A ⊆ cells L

variable {L : Links} {P : Links → Bool} {a b : Link}

theorem distinct {T : Tile} (ht : T.Valid) : (T.es.map edge).Nodup := by
  apply List.Nodup.map_on _ ht.nodup
  exact fun a ha b hb => link_inj (ht.ord a ha) (ht.ord b hb)

private theorem separate (h : ((a::L).map edge).Nodup) : edge a ∉ cells L := by
  simp only [List.map_cons,List.nodup_cons] at h
  simpa only [cells,List.mem_toFinset] using h.1

theorem pair_sound (nd : (L.map edge).Nodup) (ok : allPairs P L) :
    Play true (cells L) true (realizes P) := by
  induction L using List.twoStepInduction generalizing P with
  | nil =>
    rw [cells_nil]
    exact .done ⟨[],ok,empty_subset _⟩
  | singleton a =>
    exact (Play.half _).weaken fun _ hs _ => ⟨[a],ok,hs⟩
  | cons_cons a b L ih =>
    have na := separate nd
    simp only [List.map_cons,List.nodup_cons] at nd
    have nb : edge b ∉ cells L := by simpa only [cells,List.mem_toFinset] using nd.2.1
    have disj : Disjoint {edge a,edge b} (cells L) := by
      rw [cells_cons] at na
      simp only [mem_insert,not_or] at na
      exact disjoint_insert_left.mpr ⟨na.2,disjoint_singleton_left.mpr nb⟩
    rw [cells_cons,cells_cons,show insert (edge a) (insert (edge b) (cells L)) =
      ({edge a,edge b} : Cells) ∪ cells L by simp]
    let F (t : Links) := P (a::t) && P (b::t)
    have rest := ih (P := F) nd.2.2 ok
    apply Play.merge (Play.half _) rest disj (Or.inl rfl)
    rintro A B ⟨sa,ca⟩ ⟨s,hs,sb⟩
    have bound := card_insert_le (edge a) ({edge b} : Cells)
    rw [card_singleton] at bound
    have one : A.card ≤ 1 := by omega
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hs
    by_cases h : edge a ∈ A
    · refine ⟨a::s,ha,?_⟩
      rw [cells_cons]
      apply union_subset _ (sb.trans (subset_insert _ _))
      exact fun _ hx => mem_insert.mpr (.inl (card_le_one.mp one _ hx _ h))
    · refine ⟨b::s,hb,?_⟩
      rw [cells_cons]
      apply union_subset _ (sb.trans (subset_insert _ _))
      intro i hi
      have z := sa hi
      simp only [mem_insert,mem_singleton] at z
      rcases z with rfl | rfl
      · contradiction
      · simp

def line (P : Links → Bool) : Links → Bool
  | [] => false
  | _::s => allPairs P s

private theorem line_sound (nd : (L.map edge).Nodup) (ok : line P L) :
    Play true (cells L) false (realizes P) := by
  cases L with
  | nil => contradiction
  | cons a L =>
    rw [cells_cons]
    apply Play.take (mem_insert_self _ _)
    rw [erase_insert (separate nd)]
    exact pair_sound (List.nodup_cons.mp nd).2 ok

inductive Plan
  | fixed (moves : Links)
  | fan (first : Link) (branches : List (Link × Links))
  deriving Repr

def Plan.check (C : Plan) (P : Links → Bool) (L : Links) : Bool :=
  match C with
  | .fixed s => s.isPerm L && line P s
  | .fan x rows =>
    let r := rows.map Prod.fst
    (x::r).isPerm L && !r.isEmpty &&
    rows.all fun (a,s) => (a::s).isPerm r && line (fun t => P (a::t)) s

theorem same_cells {l r : Links} (h : l.Perm r) : cells l = cells r := by
  ext e
  simp only [mem_cells,h.mem_iff]

theorem Plan.sound {C : Plan} (nd : (L.map edge).Nodup) (ok : C.check P L) :
    Play true (cells L) false (realizes P) := by
  cases C with
  | fixed s =>
    simp only [check,Bool.and_eq_true,List.isPerm_iff] at ok
    rw [← same_cells ok.1]
    exact line_sound ((ok.1.map edge).nodup_iff.mpr nd) ok.2
  | fan x rows =>
    simp only [check,Bool.and_eq_true,List.isPerm_iff,List.all_eq_true,
      Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
    obtain ⟨⟨he,ne⟩,paths⟩ := ok
    have nd' := (he.map edge).nodup_iff.mpr nd
    rw [← same_cells he,cells_cons]
    apply Play.take (mem_insert_self _ _)
    rw [erase_insert (separate nd')]
    have rne : (cells (rows.map Prod.fst)).Nonempty := by
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨edge a,mem_cells.mpr ⟨a,ha,rfl⟩⟩
    apply Play.attack rne
    intro e he'
    obtain ⟨a,ha,rfl⟩ := mem_cells.mp he'
    obtain ⟨⟨b,s⟩,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨perm,ans⟩ := paths (b,s) hb
    have d := (perm.map edge).nodup_iff.mpr (List.nodup_cons.mp nd').2
    rw [← same_cells perm,cells_cons,erase_insert (separate d)]
    apply (line_sound (List.nodup_cons.mp d).2 ans).weaken
    rintro A _ ⟨s',hp,hs⟩
    exact ⟨b::s',hp,by rw [cells_cons]; exact insert_subset_insert _ hs⟩

end Star.Gap
