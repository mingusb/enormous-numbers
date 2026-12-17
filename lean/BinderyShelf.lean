import BinderySee

namespace Bindery
open Classical
noncomputable section

open Locks
universe u v

def stock (l : List Energy) := l ⊆ seed

variable {l r : List Energy}

theorem stock.left (h : stock (l ++ r)) : stock l :=
  fun _ u => h (List.mem_append_left _ u)

theorem stock.right (h : stock (l ++ r)) : stock r :=
  fun _ u => h (List.mem_append_right _ u)

theorem mainStock : stock (scales ++ level0 ++ level1 ++ level2 ++ level3) :=
  fun _ h => List.mem_cons_of_mem _ h

theorem shelf : stock scales := mainStock.left.left.left.left
theorem shelf0 : stock level0 := mainStock.left.left.left.right
theorem shelf1 : stock level1 := mainStock.left.left.right
theorem shelf2 : stock level2 := mainStock.left.right
theorem shelf3 : stock level3 := mainStock.right

theorem planted {x y} : plant x = plant y ↔ x = y :=
  ⟨injective,congrArg _⟩

theorem frames {A : Type u} {l : List (A → Spin)} (h : stock (sheet l))
    (x y : A → Object) (a : (fun i => plant (x i)) ∈ l)
    (b : (fun i => plant (y i)) ∈ l) (z : A) :
    visible (arc x y) 0 :=
  raw h a b z fun i j => by simp only [arc,planted]

theorem frames₂ {A : Type u} {B : Type v} {l : List (A × B → Spin)} (h : stock (sheet l))
    (x : A → Object) (y : B → Object) (f : A → B → Object)
    (a : (fun z => join (plant (x z.1)) (plant (y z.2))) ∈ l)
    (b : (fun z => plant (f z.1 z.2)) ∈ l) (z : A × B) :
    visible (both x y f) 0 := by
  apply raw h a b z
  intro i j
  constructor
  · rintro ⟨m,n,rfl,rfl⟩
    exact ⟨(m,n),rfl,rfl⟩
  rintro ⟨⟨m,n⟩,p,q⟩
  exact ⟨m,n,injective p,injective q⟩

def seen (s : List Rel) := ∀ r ∈ s, visible r 0

variable {x y : List Rel} {a : Rel}
theorem seen.cons (p : visible a 0) (q : seen x) : seen (a::x) := by
  intro r h
  rcases List.mem_cons.mp h with rfl|h
  · exact p
  exact q _ h

theorem seen.push (p : seen x) (q : seen y) : seen (x++y) :=
  fun _ h => (List.mem_append.mp h).elim (p _) (q _)

theorem seen.nil : seen [] := by simp [seen]

theorem firstColumn {α : Type u} {a : α} {l : List α} : a ∈ a::l :=
  List.mem_cons_self

theorem nextColumn {α : Type u} {a b : α} {l : List α} (h : a ∈ l) : a ∈ b::l :=
  List.mem_cons_of_mem _ h

end
end Bindery
