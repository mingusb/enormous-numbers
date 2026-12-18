import DovetailTypes

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

class Grade (A : Type u) [Track.{u}] where
  height : Nat
  mem : inside A (pools height)

attribute [local irreducible] pools

theorem retains [Track.{u}] [Layer.{u}] {A : Type u} {m n}
    (h : inside A (pools m)) (a : m ≤ n) : inside A (pools n) := by
  induction a with
  | refl => exact h
  | step _ ih => rw [pools]; exact Layer.keep ih

instance : Grade Nat where
  height := 0
  mem := by
    rw [pools]
    show Nat ∈ seed.low
    exact List.mem_cons_self

instance : Grade Bool where
  height := 0
  mem := by
    rw [pools]
    show Bool ∈ seed.low
    exact List.mem_cons_of_mem _ (List.mem_cons_self)

instance : Grade Prop where
  height := 0
  mem := by
    rw [pools]
    show Prop ∈ seed.low
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))

instance : Grade Int where
  height := 0
  mem := by
    rw [pools]
    show Int ∈ seed.low
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))

instance : Grade Unit where
  height := 0
  mem := by
    rw [pools]
    show Unit ∈ seed.low
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))

instance : Grade Empty where
  height := 0
  mem := by
    rw [pools]
    show Empty ∈ seed.low
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))

instance : Grade (Type 8) where
  height := 0
  mem := by
    rw [pools]
    show (Type 8) ∈ seed.high
    exact List.mem_cons_self

instance : Grade Tagged.{8} where
  height := 0
  mem := by
    rw [pools]
    show Tagged.{8} ∈ seed.high
    exact List.mem_cons_of_mem _ (List.mem_cons_self)

instance : Grade Message where
  height := 0
  mem := by
    rw [pools]
    show Message ∈ seed.high
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))

instance lists {A : Type u} [Track.{u}] [Layer.{u}] [a : Grade A] : Grade (List A) where
  height := a.height + 1
  mem := by rw [pools];exact Layer.list a.mem

instance maps {A : Type u} {B : Type v} [Track.{u}] [Track.{v}] [Track.{max u v}]
    [Layer.{u}] [Layer.{v}] [Edge.{u,v}] [a : Grade.{u} A] [b : Grade.{v} B] :
    Grade.{max u v} (A → B) where
  height := max a.height b.height + 1
  mem := by
    rw [pools]
    exact Edge.arr.{u,v} (retains.{u} a.mem (Nat.le_max_left _ _))
      (retains.{v} b.mem (Nat.le_max_right _ _))

def Fits (A : Type u) [Track.{u}] := inside A (pools level)

theorem fits (A : Type u) [Track.{u}] [Layer.{u}] [h : Grade A]
    (d : h.height ≤ level := by decide) : Fits A := retains h.mem d

theorem singleOp {A : Type u} [Track.{u}] [Layer.{u}] {o} (i : Fits A)
    (w : o ∈ oneSort A) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inl (.inl (.inl (Layer.one i w))))

theorem doubleOp {A : Type u} {B : Type v} [Track.{u}] [Track.{v}]
    [Track.{max u v}] [Edge.{u,v}] {o} (a : Fits.{u} A) (b : Fits.{v} B)
    (w : o ∈ twoSorts.{u,v} A B) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inl (.inl (.inl (Edge.two.{u,v} a b w))))

end
end Dovetail.Code
