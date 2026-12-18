import DovetailMessages

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! Standard maps on products, sums, lists and labelled trees. Instructions
which return a map can be composed independently of their arguments. -/
open Fusion.Dot

def product (A B : Index) : Index := A × B
def either (A B : Index) : Index := Sum A B

def join (A B : Index) (x y : Message) : Message :=
  accept A x blank fun a => accept B y blank fun b => point (a,b)

def first (A B : Index) := point (@Prod.fst A B)
def second (A B : Index) := point (@Prod.snd A B)
def inl (A B : Index) := point (@Sum.inl A B)
def inr (A B : Index) := point (@Sum.inr A B)
def empty (A : Index) := point ([] : List A)
def prepend (A : Index) (x : Message) :=
  accept A x blank fun a => point (@List.cons A a)
def len (A : Index) := point (fun l : List A => ULift.up.{8} l.length)
def cat (A : Index) := point (@List.append A)
def mem (A : Index) := point (fun x (l : List A) => ULift.up.{8} (x ∈ l))
def get (A : Index) := point (fun (l : List A) (i : Count) (x : A) => (l[i.down]?).getD x)
def keep (A : Index) :=
  point (fun (p : A → Mark) (l : List A) => l.filter (fun x => decide (p x).down))
def map (A B : Index) := point (fun f => @List.map A B f)
def flat (A B : Index) := point (fun f => @List.flatMap A B f)

def leaf (A B C D : Index) := point (@Fusion.Shape.atom A B C D)
def unaryNode (A B C D : Index) := point (@Fusion.Shape.pendant A B C D)
def fork (A B C D : Index) := point (@Fusion.Shape.bridge A B C D)
def fan (A B C D : Index) :=
  point (fun w (f : Count → Tree A B C D) => Fusion.Shape.spray w (fun i => f (.up i)))

def containers : List Op :=
  [post.{9} product,post.{9} either,post.{9} join,post.{9} first,post.{9} second,
   post.{9} inl,post.{9} inr,post.{9} (@List.{8}),post.{9} empty,post.{9} prepend,
   post.{9} len,post.{9} cat,post.{9} mem,post.{9} get,post.{9} keep,
   post.{9} map,post.{9} flat,post.{9} Tree,post.{9} leaf,post.{9} unaryNode,
   post.{9} fork,post.{9} fan]

end
end Dovetail.Code
