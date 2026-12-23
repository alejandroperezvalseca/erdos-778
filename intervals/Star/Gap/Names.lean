/- Selecting new vertex labels. This is the coverage argument for the
   finite enumeration, independent of the actual list of templates. -/
import Star.Gap.Rule

open Finset
namespace Star.Gap
variable {n : ℕ} {X : Finset ℕ} {G : Pos} {f g : Perm}

def Fixes (n : ℕ) (f : Perm) : Prop := ∀ i, i < n → f i = i

theorem Fixes.above (h : Fixes n f) {i : ℕ} (hi : n ≤ i) : n ≤ f i := by
  by_contra! h'
  have he := f.injective (h _ h')
  omega

theorem Fixes.thenPerm (h : Fixes n f) (k : Fixes (n+1) g) : Fixes n (f.trans g) := by
  intro i hi
  rw [Equiv.trans_apply,h i hi,k i (by omega)]

theorem Fixes.board (h : Fixes n f) (hg : Inside G n) : G.lab f = G := by
  refine Pos.ext ?_ ?_ rfl
  · change G.free.image _ = _
    convert image_id (s:=G.free) using 1
    apply image_congr
    intro e he
    obtain ⟨i,hi,j,hj,_,rfl⟩ := endpoints (hg.1 he)
    rw [Sym2.map_mk,h _ (mem_range.mp hi),h _ (mem_range.mp hj)]
    rfl
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    change G.p (f.symm (f j)) = G.p (f j)
    rw [Equiv.symm_apply_apply]
    by_cases hj : j < n
    · rw [h _ hj]
    · rw [hg.2 _ (le_of_not_gt hj),hg.2 _ (h.above (le_of_not_gt hj))]

theorem Fixes.pad (h : Fixes n f) (hn : 2 ≤ n) (hg : Inside G n) (X : Finset ℕ) :
    (G.pad X).lab f = G.pad (X.image f) := by
  rw [lab_pad (f := f) _ _ (.inl ⟨h 0 (by omega),h 1 (by omega)⟩), h.board hg]

theorem Fixes.apart (h : Fixes n f) (hx : Apart n X) : Apart n (X.image f) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h.above (hx _ hj)

private theorem send (n i : ℕ) (hi : n ≤ i) :
    ∃ f : Perm, Fixes n f ∧ f i = n := by
  refine ⟨Equiv.swap i n,fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_left ..⟩

theorem send_two {i j : ℕ} (hi : n ≤ i) (hj : n ≤ j) (hne : i ≠ j) :
    ∃ f : Perm, Fixes n f ∧ f i = n ∧ f j = n+1 := by
  obtain ⟨f,hf,fi⟩ := send n i hi
  have b := hf.above hj
  have ne := f.injective.ne hne
  obtain ⟨g,hg,gj⟩ := send (n+1) (f j) (by omega)
  exact ⟨f.trans g,hf.thenPerm hg,by rw [Equiv.trans_apply,fi,hg _ (by omega)],gj⟩

private theorem next_name (hx : Apart n X) (x : ℕ) (h : x ∉ X) :
    ∃ f : Perm, Fixes n f ∧ f x < n+1 ∧ Apart (n+1) (X.image f) := by
  have pick : ∃ i, n ≤ i ∧ i ∉ X ∧ (n ≤ x → i = x) := by
    by_cases b : n ≤ x
    · exact ⟨x,b,h,fun _ => rfl⟩
    refine ⟨n+X.sup id+1,by omega,?_,fun a => (b a).elim⟩
    intro hh
    have := Finset.le_sup (f:=id) hh
    simp only [id_eq] at this
    omega
  obtain ⟨i,hi,ho,hx'⟩ := pick
  obtain ⟨f,hf,fi⟩ := send n i hi
  refine ⟨f,hf,?_,?_⟩
  · by_cases hm : x < n
    · rw [hf _ hm]; omega
    · rw [← hx' (by omega),fi]; omega
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := hf.above (hx _ hj)
    have := f.injective.ne (show i ≠ j from fun he => ho (he.symm ▸ hj))
    omega

theorem new_names (hx : Apart n X) (x y : ℕ) (h : x ∉ X) (k : y ∉ X) :
    ∃ f : Perm, Fixes n f ∧ f x < n+2 ∧ f y < n+2 ∧ Apart (n+2) (X.image f) := by
  obtain ⟨f,hf,fx,hm⟩ := next_name hx x h
  have no : f y ∉ X.image f := mt (img f.injective).mp k
  obtain ⟨g,hg,gy,ho⟩ := next_name hm (f y) no
  rw [image_image] at ho
  exact ⟨f.trans g,hf.thenPerm hg,by rw [Equiv.trans_apply,hg _ fx]; omega,gy,ho⟩

theorem take_two (hv : X.card % 2 = 0) (hne : X ≠ ∅) (x y : ℕ) :
    ∃ i ∈ X, ∃ j ∈ X, i ≠ j ∧ x ∉ X \ {i,j} ∧ y ∉ X \ {i,j} := by
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have hc : (X ∩ {x,y}).card ≤ 2 := by
    have h := card_insert_le x ({y} : Finset ℕ)
    rw [card_singleton] at h
    exact (card_le_card inter_subset_right).trans h
  obtain ⟨A,ha,hX,ca⟩ := exists_subsuperset_card_eq inter_subset_left hc (by omega)
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ca
  refine ⟨i,hX (by simp),j,hX (by simp),hij,fun h => ?_,fun h => ?_⟩
  · have := mem_sdiff.mp h
    exact this.2 (ha (mem_inter.mpr ⟨this.1,by simp⟩))
  · have := mem_sdiff.mp h
    exact this.2 (ha (mem_inter.mpr ⟨this.1,by simp⟩))

end Star.Gap
