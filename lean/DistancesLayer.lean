import DistancesCapture

namespace Distances
open Classical
noncomputable section

open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}

/-- Each row has one independent sample at each level. -/
structure Shelf (s : Size.{u}) where
  get : Row → Sample.{u}
  covers : ∀ t, ∃ i, get i = t
  vi : Field.{u} → Ink
  ti : Field.{u+1} → Ink
  value : ∀ t, pigment (s.showAt t) = vi t
  type : ∀ A, pigment (s.name A) = ti (bundle A)
  left : ∀ ⦃f⦄, f ∈ specimens get vi → f ∈ columns
  right : ∀ ⦃f⦄, f ∈ spaces get ti → f ∈ columns

def floor0 : Shelf Rooks.small where
  get := Row.a
  covers := fun t => ⟨{ origin 0 with a := t },rfl⟩
  vi := ink0
  ti := ink1
  value := fun _ => rfl
  type := fun _ => rfl
  left := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]
  right := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]

def floor1 : Shelf Rooks.middle where
  get := Row.b
  covers := fun t => ⟨{ origin 0 with b := t },rfl⟩
  vi := ink1
  ti := ink2
  value := fun _ => rfl
  type := fun _ => rfl
  left := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]
  right := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]

def floor2 : Shelf Rooks.large where
  get := Row.c
  covers := fun t => ⟨{ origin 0 with c := t },rfl⟩
  vi := ink2
  ti := ink3
  value := fun _ => rfl
  type := fun _ => rfl
  left := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]
  right := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]

def floor3 : Shelf Rooks.upper where
  get := Row.d
  covers := fun t => ⟨{ origin 0 with d := t },rfl⟩
  vi := ink3
  ti := ink4
  value := fun _ => rfl
  type := fun _ => rfl
  left := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]
  right := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]

variable {s : Size.{u}}

theorem Shelf.display (d : Shelf s) {f : Sample.{u} → Field.{u}}
    (h : (fun i => d.vi (f (d.get i))) ∈ specimens d.get d.vi) :
    marked (fun i => s.showAt (f (d.get i))) := by
  unfold marked
  simp only [d.value]
  exact d.left h

theorem Shelf.title (d : Shelf s) {f : Sample.{u} → Type u}
    (h : (fun i => d.ti (bundle (f (d.get i)))) ∈ spaces d.get d.ti) :
    marked (fun i => s.name (f (d.get i))) := by
  unfold marked
  simp only [d.type]
  exact d.right h

def element (v : Field.{u}) : Sample.{u} := plain v.1 v.1 v v

def spacesOf (A B : Type u) : Sample.{u} := { neutral with α := A, β := B }

theorem Shelf.visible (d : Shelf s) : marked (fun i => s.showAt (d.get i).v) :=
  d.display (f:=Sample.v) (by simp [specimens])

theorem Shelf.named (d : Shelf s) : marked (fun i => s.name (d.get i).α) :=
  d.title (f:=Sample.α) (by simp [spaces])

theorem present (x : Card) : ∃ i f, marked f ∧ f i = x := by
  cases x with
  | low v =>
    obtain ⟨i,b⟩ := floor0.covers (element v)
    exact ⟨i,_,floor0.visible,by rw [b]; rfl⟩
  | mid v =>
    obtain ⟨i,b⟩ := floor1.covers (element v)
    exact ⟨i,_,floor1.visible,by rw [b]; rfl⟩
  | high v =>
    obtain ⟨i,b⟩ := floor2.covers (element v)
    exact ⟨i,_,floor2.visible,by rw [b]; rfl⟩
  | top v =>
    obtain ⟨i,b⟩ := floor3.covers (element v)
    exact ⟨i,_,floor3.visible,by rw [b]; rfl⟩
  | sky A =>
    obtain ⟨i,b⟩ := floor3.covers (spacesOf A A)
    exact ⟨i,_,floor3.named,by rw [b]; rfl⟩

end
end Distances
