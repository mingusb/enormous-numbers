import DovetailCards

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! Instructions on tagged data. Tags, paired fields, dependent
products, predicates and ordinary polymorphic constructors are
available to a program. None of these inspects a machine schedule. -/

open Fusion.Dot

abbrev Index := Type 8
abbrev Mark := ULift.{8} Prop
abbrev Count := ULift.{8} Nat

def byPair (f : Message → Message → Message) : Message → Message
  | .pair x y => f x y
  | _ => .blank

def bySpace (f : Index → Message) : Message → Message
  | .space A => f A
  | _ => .blank

def byValue (f : Index → Message → Message) : Message → Message
  | .point (A:=A) x => f A (.point x)
  | _ => .blank

def typeOr (B : Index) : Message → Index
  | .space A => A
  | _ => B

def accept {Z : Type u} (A : Index) (d : Message) (fail : Z) (k : A → Z) : Z :=
  match d with
  | .point (A:=B) x => if h : B = A then k (cast h x) else fail
  | _ => fail

def evalAt (A B : Index) (f x : Message) : Message :=
  accept (A → B) f blank fun g => accept A x blank fun v => point (g v)

def sectionAt (X : Nat → Index) (f i : Message) : Message :=
  accept ((n : Nat) → X n) f blank fun g =>
    accept Count i blank fun v => point (g v.down)

def graph (X : Type u) (Y : X → Index) (f : X → Message) (out : ((x : X) → Y x) → Message) : Message :=
  if h : ∃ g : (x : X) → Y x, ∀ i, point (g i) = f i
  then out (choose h) else blank

def realize (A B : Index) (f : Message → Message) :=
  graph A (fun _ => B) (fun a => f (point a)) point

def assemble (X : Nat → Index) (f : Nat → Message) := graph Nat X f point

def chooseAt (A : Index) (p : Message → Prop) : Message :=
  if h : ∃ a : A, p (point a) then point (choose h) else blank

def allAt (A : Index) (p : Message → Prop) := ∀ a : A, p (point a)

def restrict (A : Index) (p : Message) : Message :=
  accept (A → Mark) p blank fun f => space {a // (f a).down}

def constrain (A : Index) (p x : Message) : Message :=
  accept A x blank fun a => accept (A → Mark) p blank fun f =>
    if h : (f a).down then point (⟨a,h⟩ : {v // (f v).down}) else blank

def project (A : Index) (p x : Message) : Message :=
  accept (A → Mark) p blank fun f =>
    accept {a // (f a).down} x blank fun b => point b.val

def countCase (d : Message) (f : Nat → Message) : Message :=
  accept Count d blank fun n => f n.down

def raise {A : Type} (x : A) := point (ULift.up.{8} x)
def putCount := @raise Nat
def putMark := @raise Prop
def arrow (X Y : Index) := X → Y
def family (X : Nat → Index) := (n : Nat) → X n

def ports : List Op :=
  [post.{9} blank,post.{9} space,post.{9} pair,post.{9} byPair,
   post.{9} bySpace,post.{9} byValue,post.{9} typeOr,
   post.{9} evalAt,post.{9} sectionAt,post.{9} realize,post.{9} assemble,
   post.{9} chooseAt,post.{9} allAt,post.{9} restrict,post.{9} constrain,
   post.{9} project,post.{9} countCase,post.{9} putCount,
   post.{9} putMark,post.{9} arrow,post.{9} family,
   post.{9} (@raise Bool),post.{9} (@raise Unit),post.{9} (@raise Int)]

end
end Dovetail.Code
