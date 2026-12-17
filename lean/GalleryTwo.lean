import GalleryTrace

/-! The second witness costs just one more relational product.
Changing one part twice leaves every fixed part unchanged. -/

namespace Galleries
open Classical
noncomputable section

open Exchanges (Office Test Direction move)
attribute [local irreducible] swatches backgrounds depth Exchanges.rounds Exchanges.lenses Exchanges.checks

variable {n : Nat} {p : Test}

theorem prints.extend (a : prints n p) {m} (b : n ≤ m) : prints m p :=
  art.pad a b

theorem prints.first (a : prints n p) (d : Direction) :
    prints (n+1) (fun x => ∃ y, move d x y ∧ p y) := by
  apply (((line0 d).pad (Nat.zero_le n)).via a).sameAs
  intro x _
  constructor
  · rintro ⟨y,b,e⟩
    exact ⟨_,acts b,e⟩
  rintro ⟨y,b,e⟩
  exact ⟨_,realizes b,show p (office (replace x y)) from by rw [replaced];exact e⟩

theorem prints.second (a : prints n p) (d : Direction) :
    prints (n+2) (fun x => ∃ y z, y ≠ z ∧ (move d x y ∧ p y) ∧ (move d x z ∧ p z)) := by
  have link := (line0 d).pad (Nat.zero_le n)
  have distinct := link.take (identical.neg.pad (Nat.zero_le n))
  have two := (art.pad a (Nat.le_succ n)).take (distinct.via a)
  apply ((link.pad (Nat.le_succ n)).via two).sameAs
  intro x _
  constructor
  · rintro ⟨y,g,h,z,⟨u,v⟩,b⟩
    exact ⟨_,_,fun e => v (separate u e),⟨acts g,h⟩,acts (walk g u),b⟩
  rintro ⟨y,z,w,⟨a,b⟩,c,e⟩
  have d1 := realizes a
  have d2 := realizes c
  have v : replace x y ≠ replace x z := fun t => w
    ((replaced x y).symm.trans ((congrArg office t).trans (replaced x z)))
  refine ⟨_,d1,?_,_,⟨walk (turnLine d1) d2,v⟩,?_⟩
  · change p (office (replace x y))
    rwa [replaced]
  change p (office (replace x z))
  rwa [replaced]

theorem refine {l} (u : copies n l) : copies (n+2) (Exchanges.refine l) := by
  intro f a
  rcases List.mem_append.mp a with e|e
  · exact (u _ e).extend (Nat.le_add_right _ _)
  obtain ⟨d,_,t⟩ := List.mem_flatMap.mp e
  obtain ⟨c,_,v⟩ := List.mem_flatMap.mp t
  have b := chip u c
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl
  · exact (b.first d).extend (Nat.le_succ _)
  exact b.second d

theorem layoutTests (m : Nat) : copies (1+2*m) (Exchanges.tests m) := by
  induction m with
  | zero => exact initial
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Exchanges.tests]
    exact refine ih

end
end Galleries
