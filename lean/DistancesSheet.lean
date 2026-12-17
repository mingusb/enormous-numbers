import DistancesGraph

/-! An experiment is a table of mathematical data. The only
observation is which cells of its expansion have equal contents.
Each column has a level as well as a typed value. -/
namespace Distances
open Classical
noncomputable section

universe u
abbrev Field.{l} := (A : Type l) × A
abbrev bundle {A : Type u} (x : A) : Field.{u} := ⟨A,x⟩

structure Sample.{l} where
  α : Type l
  β : Type l
  v : Field.{l}
  w : Field.{l}
  fn : v.1 → w.1
  seq : List v.1

def plain (A B : Type u) (v w : Field.{u}) : Sample.{u} :=
  ⟨A,B,v,w,fun _ => w.2,[]⟩

def neutral.{l} : Sample.{l} :=
  plain (ULift.{l} Nat) (ULift.{l} Nat)
    (bundle (ULift.up.{l} 0)) (bundle (ULift.up.{l} 0))

structure Row where
  index : Nat
  a : Sample.{0}
  b : Sample.{1}
  c : Sample.{2}
  d : Sample.{3}

def origin (n : Nat) : Row := ⟨n,neutral,neutral,neutral,neutral⟩

abbrev Ink := Nat × Field.{4}
abbrev Column := Row → Ink

def ink0 (v : Field.{0}) : Ink := (0,bundle (bundle (bundle (bundle v))))
def ink1 (v : Field.{1}) : Ink := (1,bundle (bundle (bundle v)))
def ink2 (v : Field.{2}) : Ink := (2,bundle (bundle v))
def ink3 (v : Field.{3}) : Ink := (3,bundle v)
def ink4 (v : Field.{4}) : Ink := (4,v)

def specimens (s : Row → Sample.{u}) (ink : Field.{u} → Ink) : List Column :=
  [fun r => ink (s r).v, fun r => ink (s r).w,
   fun r => ink (bundle (s r).fn), fun r => ink (bundle ((s r).fn (s r).v.2)),
   fun r => ink (bundle ((s r).v.2,(s r).w.2)),
   fun r => ink (bundle (s r).seq), fun r => ink (bundle ((s r).v.2 :: (s r).seq)),
   fun r => ink (bundle ([] : List (s r).α))]

def spaces (s : Row → Sample.{u}) (ink : Field.{u+1} → Ink) : List Column :=
  [fun r => ink (bundle (s r).α), fun r => ink (bundle (s r).β),
   fun r => ink (bundle (s r).v.1), fun r => ink (bundle (s r).w.1),
   fun r => ink (bundle ((s r).α × (s r).β)), fun r => ink (bundle ((s r).α → (s r).β)),
   fun r => ink (bundle (List (s r).α)), fun r => ink (bundle (s r).v)]

def promoted.{i,j} (s : Row → Sample.{i}) (ink : Field.{max i j} → Ink)
    (above : Field.{(max i j)+1} → Ink) : List Column :=
  [fun r => ink (bundle (ULift.up.{j} (s r).v.2)),
   fun r => above (bundle (ULift.{j} (s r).α))]

def standards : List Column :=
  [fun r => ink0 (bundle r.index), fun r => ink0 (bundle r.index.succ),
   fun _ => ink0 (bundle 0), fun _ => ink0 (bundle True),
   fun _ => ink0 (bundle true), fun _ => ink0 (bundle ()),
   fun _ => ink1 (bundle Nat), fun _ => ink1 (bundle Prop),
   fun _ => ink1 (bundle Bool), fun _ => ink1 (bundle Unit),
   fun _ => ink2 (bundle Type), fun _ => ink2 (bundle Field.{0}),
   fun _ => ink3 (bundle (Type 1)), fun _ => ink3 (bundle Field.{1}),
   fun _ => ink4 (bundle (Type 2)), fun _ => ink4 (bundle Field.{2})]

def columns :=
  standards ++
  specimens Row.a ink0 ++ specimens Row.b ink1 ++ specimens Row.c ink2 ++ specimens Row.d ink3 ++
  spaces Row.a ink1 ++ spaces Row.b ink2 ++ spaces Row.c ink3 ++ spaces Row.d ink4 ++
  promoted.{0,1} Row.a ink1 ink2 ++ promoted.{0,2} Row.a ink2 ink3 ++
  promoted.{0,3} Row.a ink3 ink4 ++ promoted.{1,2} Row.b ink2 ink3 ++
  promoted.{1,3} Row.b ink3 ink4 ++ promoted.{2,3} Row.c ink3 ink4

end
end Distances
