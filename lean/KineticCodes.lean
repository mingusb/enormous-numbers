import KineticObserve

namespace Kinetic
open Classical
noncomputable section

universe u v w
class Sized (α : Sort u) where
  index : Type 1
  get : index → α
  covers : ∀ x : α, ∃ i, get i = x

instance (α : Type 1) : Sized α := ⟨α,id,fun x => ⟨x,rfl⟩⟩
instance (α : Type) : Sized α :=
  ⟨ULift.{1} α,ULift.down,fun x => ⟨ULift.up x,rfl⟩⟩
instance (p : Prop) : Sized p :=
  ⟨ULift.{1} (PLift p),fun x => x.down.down,fun x => ⟨ULift.up (.up x),rfl⟩⟩

theorem showsRange {α : Sort u} [Sized α] (f : α → Signal) (s) :
    (∃ a, f a = s) ↔ ∃ i, f (Sized.get i) = s := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨i,h⟩ := Sized.covers a
    exact ⟨i,congrArg f h⟩
  exact fun ⟨i,h⟩ => ⟨_,h⟩

def spread {α : Sort u} (f : α → Signal) := port fun x => ∃ a, f a = x

theorem inSpread {α : Sort u} [Sized α] (f : α → Signal) (x) :
    has (spread f) x ↔ ∃ a, f a = x :=
  portHas (f:=fun i => f (Sized.get i)) (showsRange f) x

class Code (α : Sort u) where
  send : α → Signal
  exact : ∀ {x y}, send x = send y → x = y

export Code (send)

def field (α : Sort u) [Code α] := spread (@send α _)

theorem sent {α : Sort u} [Sized α] [Code α] (x : α) : has (field α) (send x) :=
  (inSpread _ _).mpr ⟨x,rfl⟩

theorem getField {α : Sort u} [Sized α] [Code α] {s} (w : has (field α) s) :
    ∃ x : α, send x = s := (inSpread _ _).mp w

theorem inject {α : Sort u} [Code α] {x y : α} :
    send x = send y ↔ x = y := ⟨Code.exact,congrArg _⟩

instance : Code Nat := ⟨digit,fun h => digitEq.mp h⟩
instance : Code Prop := ⟨flag,fun h => flagEq.mp h⟩
instance : Code Type := ⟨tag,fun h => tagEq.mp h⟩
instance (p : Prop) : Code p := ⟨fun _ => digit 0,fun _ => rfl⟩
abbrev asToken (A : Type) : Code A := ⟨token A,fun p => tokenEq.mp p⟩

theorem nums : field Nat = numbers := by
  apply portOn
  exact showsRange (@send Nat _)

theorem tags : field Type = labels := by
  apply portOn
  exact fun _ => Iff.rfl

theorem labeled (A : Type) : @field A (asToken A) = tokens (tag A) := by
  unfold field spread tokens
  apply congrArg port
  funext s
  apply propext
  constructor
  · exact fun ⟨a,h⟩ => ⟨A,a,rfl,h⟩
  rintro ⟨B,b,e,q⟩
  cases tagEq.mp e
  exact ⟨b,q⟩

def graph {α : Sort u} [Code α] (f : α → Signal) :=
  spread fun a => pair (send a) (f a)

theorem readGraph {α : Sort u} [Code α] [Sized α] (f : α → Signal) (a : α) :
    look (graph f) (send a) = f a := by
  apply unique
  intro y
  rw [graph,inSpread]
  constructor
  · rintro ⟨x,h⟩
    rw [← inject.mp (pairEq.mp h).1]
    exact (pairEq.mp h).2
  exact fun h => ⟨a,pairEq.mpr ⟨rfl,h⟩⟩

instance (priority:=low) functionCode {α : Sort u} {β : α → Sort v} [Code α] [Sized α]
    [∀ a, Code (β a)] : Code ((a : α) → β a) where
  send f := graph fun a => send (f a)
  exact := by
    intro f g e
    funext a
    apply Code.exact
    have q := congrArg (fun s => look s (send a)) e
    rwa [readGraph,readGraph] at q

theorem readApp {α : Sort u} {β : α → Sort v} [Code α] [Sized α]
    [∀ a, Code (β a)] (f : ∀ a, β a) (x : α) :
    look (send f) (send x) = send (f x) :=
  readGraph _ x

end
end Kinetic
