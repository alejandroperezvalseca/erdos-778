/- Relabeling blocks, with the option of weakening the initial scores. -/
import Rows.Three

open Finset Star
namespace Rows
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {p : V → ℤ}
  {q : D → ℤ} {X : Finset V} {Y : Finset D} {b : ℤ} {c d : Bool → ℤ}
  {P : Prop} {a t : Bool} {x y z : D}

theorem Job.copy (h : Job p X b P a t c) (f : V → D) (hf : Function.Injective f)
    (g : Bool ≃ Bool) (hs : X.image f = Y)
    (ht : ∀ i, c i ≤ d (g i)) (hp : ∀ x ∈ X, q (f x) ≤ p x) :
    Job q Y b P a t d := by
  let k : Bool × V → Bool × D := fun e => (g e.1,f e.2)
  have hk : Function.Injective k := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    simpa [k,hf.eq_iff] using h
  have he : (grid X).image k = grid Y := by
    subst Y
    ext ⟨j,v⟩
    constructor
    · intro hz
      obtain ⟨⟨i,u⟩,hu,huv⟩ := mem_image.mp hz
      exact grid_mem.mpr (mem_image.mpr ⟨u,grid_mem.mp hu,congrArg Prod.snd huv⟩)
    · intro hz
      obtain ⟨u,hu,huv⟩ := mem_image.mp (grid_mem.mp hz)
      exact mem_image.mpr ⟨(g.symm j,u),by simpa,by simp [k,huv]⟩
  have hc : Y.card = X.card := by rw [←hs,card_image_of_injective _ hf]
  have hi {x : V} (hx : x ∈ X) : f x ∈ Y := hs ▸ mem_image_of_mem f hx
  unfold Job
  rw [←he]
  apply Play.rename hk h
  rintro A _ ⟨ha,cover,l,hl,lh,row,wit⟩
  have le (x : V) (hx : x ∈ X) : level q (A.image k) (f x) ≤ level p A x := by
    simp only [level,filter_image,card_image_of_injective _ hk,k,hf.eq_iff]
    have := hp x hx
    omega
  have sub : A.image k ⊆ grid Y := he ▸ image_mono k ha
  refine ⟨sub,?_,l,hl,lh,?_,?_⟩
  · intro y hy
    rw [←hs] at hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := le x hx
    rcases cover _ hx with h' | ⟨z,hz,h'⟩
    · exact Or.inl (this.trans h')
    · exact Or.inr ⟨_,hi hz,by have := le z hz; omega⟩
  · intro j
    obtain ⟨i,rfl⟩ := g.surjective j
    have eq : shift Y (A.image k) (g i) = shift X A i := by
      simp only [shift,filter_image,card_image_of_injective _ hk,k,hc,g.injective.eq_iff]
    rw [eq]
    have := ht i
    have := row i
    omega
  · intro need
    obtain ⟨y,hy,hw⟩ := wit need
    exact ⟨_,hi hy,(le y hy).trans hw⟩

def rowSwap (i : Bool) : Bool ≃ Bool where
  toFun j := if j then i else !i
  invFun j := if j = i then true else false
  left_inv := by intro j; cases i <;> cases j <;> rfl
  right_inv := by intro j; cases i <;> cases j <;> rfl

theorem triple {p : Fin 3 → ℤ} (h : Job p univ b True a true c)
    (hi : x ≠ y) (hj : y ≠ z) (hk : x ≠ z) (i : Bool)
    (ht : ∀ j, c j ≤ d (rowSwap i j))
    (hx : q x ≤ p 0) (hy : q y ≤ p 1) (hz : q z ≤ p 2) :
    Job q {x,y,z} b True a true d := by
  let f : Fin 3 → D := fun n => if n = 0 then x else if n = 1 then y else z
  have cases3 (n : Fin 3) : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  have hf : Function.Injective f := by
    intro m n e
    rcases cases3 m with rfl|rfl|rfl <;> rcases cases3 n with rfl|rfl|rfl <;>
      simp_all [f,Ne.symm hi,Ne.symm hj,Ne.symm hk]
  have hs : (univ : Finset (Fin 3)).image f = {x,y,z} := by
    have h3 : (univ : Finset (Fin 3)) = {0,1,2} := by decide
    rw [h3]
    simp [f]
  apply h.copy f hf (rowSwap i) hs ht
  intro n _
  rcases cases3 n with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz

theorem cycle_three (hi : x ≠ y) (hj : y ≠ z) (hk : x ≠ z)
    (hx : q x ≤ 2) (hy : q y ≤ -2) (hz : q z ≤ 0) :
    Job q {x,y,z} 2 True false true (fun _ => 1) :=
  triple (Three.run Three.table_one) hi hj hk true (fun _ => le_rfl) hx hy hz

theorem asymmetric_three (hi : x ≠ y) (hj : y ≠ z) (hk : x ≠ z) (i : Bool)
    (hx : q x ≤ 1) (hy : q y ≤ -1) (hz : q z ≤ -1) :
    Job q {x,y,z} 1 True true true (fun j => if j = i then -1 else 1) := by
  apply triple (Three.run Three.table_two) hi hj hk i _ hx hy hz
  intro j
  cases i <;> cases j <;> decide

end Rows
