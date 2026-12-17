import DistancesImages

namespace Distances
open Classical
noncomputable section

open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}

theorem upLevel {s : Size.{u}} {t : Size.{u+1}} (d : Shelf s) (a : Shelf t)
    (k : d.ti = a.vi)
    (l : (fun _ => pigment (t.name (Type u))) ∈ standards)
    (r : (fun _ => pigment (t.name Field.{u})) ∈ standards)
    (w : p ∈ Rooks.next s t) : captured p := by
  simp [Rooks.next] at w
  rcases w with rfl|rfl|rfl
  · have v : marked (fun i => t.dot (d.get i).v) := by
      unfold marked
      simp only [Rooks.Size.dot,a.value,← k]
      apply d.right
      simp [spaces,bundle]
    refine edge d.visible v ?_
    intro x y _
    constructor
    · rintro ⟨b,rfl,rfl⟩
      obtain ⟨i,z⟩ := d.covers (element b)
      exact ⟨i,by rw [z]; rfl,by rw [z]; rfl⟩
    exact fun ⟨i,a,b⟩ => ⟨(d.get i).v,a,b⟩
  · exact fixed (standard l)
  exact fixed (standard r)

theorem transport {s : Size.{u}} {t : Size.{max u v}} (d : Shelf s) (a : Shelf t)
    (k : ∀ ⦃f⦄, f ∈ promoted.{u,v} d.get a.vi a.ti → f ∈ columns)
    (w : p ∈ Rooks.lifts.{u,v} s t) : captured p := by
  simp [Rooks.lifts] at w
  rcases w with rfl|rfl
  · have v' : marked (fun i => t.name (ULift.{v} (d.get i).α)) := by
      unfold marked
      simp only [a.type]
      exact k (by simp [promoted])
    refine edge d.named v' ?_
    intro x y _
    constructor
    · rintro ⟨A,rfl,rfl⟩
      obtain ⟨i,z⟩ := d.covers (spacesOf A A)
      exact ⟨i,by rw [z]; rfl,by rw [z]; rfl⟩
    exact fun ⟨i,b,c⟩ => ⟨(d.get i).α,b,c⟩
  have v' : marked (fun i => t.dot (ULift.up.{v} (d.get i).v.2)) := by
    unfold marked
    simp only [Rooks.Size.dot,a.value]
    exact k (by simp [promoted])
  refine edge d.visible v' ?_
  intro x y _
  constructor
  · rintro ⟨v,rfl,rfl⟩
    obtain ⟨i,z⟩ := d.covers (element v)
    exact ⟨i,by rw [z]; rfl,by rw [z]; rfl⟩
  exact fun ⟨i,b,c⟩ => ⟨(d.get i).v,b,c⟩

theorem capturedAll (u : p ∈ Rooks.checks) : captured p := by
  simp only [Rooks.checks,List.mem_append] at u
  rcases u with u|h
  case inr =>
    refine transport.{2,3} floor2 floor3 ?_ h
    intro f t
    change f ∈ promoted.{2,3} Row.c ink3 ink4 at t
    simp only [columns,List.mem_append,t,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{1,3} floor1 floor3 ?_ h
    intro f t
    change f ∈ promoted.{1,3} Row.b ink3 ink4 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{1,2} floor1 floor2 ?_ h
    intro f t
    change f ∈ promoted.{1,2} Row.b ink2 ink3 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{0,3} floor0 floor3 ?_ h
    intro f t
    change f ∈ promoted.{0,3} Row.a ink3 ink4 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{0,2} floor0 floor2 ?_ h
    intro f t
    change f ∈ promoted.{0,2} Row.a ink2 ink3 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{0,1} floor0 floor1 ?_ h
    intro f t
    change f ∈ promoted.{0,1} Row.a ink1 ink2 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine upLevel floor2 floor3 rfl ?_ ?_ h <;>
      simp [standards,Rooks.upper,pigment]
  rcases u with u|h
  case inr =>
    refine upLevel floor1 floor2 rfl ?_ ?_ h <;>
      simp [standards,Rooks.large,pigment]
  rcases u with u|h
  case inr =>
    refine upLevel floor0 floor1 rfl ?_ ?_ h <;>
      simp [standards,Rooks.middle,pigment]

  rcases u with (((k|k)|k)|k)|k
  · exact core k
  · exact floor0.images k
  · exact floor1.images k
  · exact floor2.images k
  exact floor3.images k

end
end Distances
