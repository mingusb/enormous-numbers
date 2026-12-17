import CensusSample

/-! Tables of incidence on simple spaces. A row is a tape and a tuple.
The ambient carrier M can be any type at level 2. Coordinates can have
different sorts. The same incidence table is used at every M. -/
namespace Census
open Classical
noncomputable section

inductive Axis where
  | point | number | truth | family | element | classOf | member
  | arrow (a b : Axis)
  | series (a : Axis)
deriving DecidableEq

abbrev Element := (A : Type) × A
abbrev Member := (A : Type 1) × A

def Space (M : Type 2) : Axis → Type 2
  | .point => M
  | .number => ULift.{2} Nat
  | .truth => ULift.{2} Prop
  | .family => ULift.{2} Type
  | .element => ULift.{2} Element
  | .classOf => Type 1
  | .member => Member
  | .arrow a b => Space M a → Space M b
  | .series a => List (Space M a)

abbrev Coord (M : Type 2) := (a : Axis) × Space M a
abbrev Column := (M : Type 2) → Tape → List (Coord M) → Prop

def valid (d : Axis) : Column := fun _ _ l => ∃ x r, l = ⟨d,x⟩ :: r

def relation (R : ∀ M, Coord M → Coord M → Prop) : Column :=
  fun M _ l => ∃ x y r, l = x::y::r ∧ R M x y

def ternary (R : ∀ M, Coord M → Coord M → Coord M → Prop) : Column :=
  fun M _ l => ∃ x y z r, l = x::y::z::r ∧ R M x y z

def equation : Column := relation fun _ x y => x = y

def action : Column := ternary fun M x y z =>
  ∃ (a b : Axis) (f : Space M (.arrow a b)) (v : Space M a),
    x = ⟨.arrow a b,f⟩ ∧ y = ⟨a,v⟩ ∧ z = ⟨b,f v⟩

def sign : Column := fun _ _ l => ∃ r, l = ⟨.truth,ULift.up True⟩ :: r
def origin : Column := fun _ _ l => ∃ r, l = ⟨.number,ULift.up 0⟩ :: r
def successor : Column := relation fun _ x y =>
  ∃ n : Nat, x = ⟨.number,ULift.up n⟩ ∧ y = ⟨.number,ULift.up (n+1)⟩

def bitAt : Column := fun _ z l =>
  ∃ i : Nat, ∃ r, l = ⟨.number,ULift.up i⟩::r ∧ z i = true

def baseOf : Column := relation fun _ x y =>
  ∃ t : Element, x = ⟨.element,ULift.up t⟩ ∧ y = ⟨.family,ULift.up t.1⟩

def fiberOf : Column := relation fun _ x y =>
  ∃ t : Member, x = ⟨.member,t⟩ ∧ y = ⟨.classOf,t.1⟩

def emptyList : Column := fun _ _ l => ∃ a r, l = ⟨.series a,[]⟩ :: r
def joins : Column := ternary fun M x y z =>
  ∃ (a : Axis) (v : Space M a) (s : List (Space M a)),
    x = ⟨a,v⟩ ∧ y = ⟨.series a,s⟩ ∧ z = ⟨.series a,v::s⟩

def extra (p : Column) : Column := fun M z l => ∃ x, p M z (x :: l)
def drop (p : Column) : Column := fun M z l => p M z l.tail
def skip (p : Column) : Column := fun M z l =>
  p M z (match l with | [] => [] | h::r => h::r.tail)
def exchange (p : Column) : Column := fun M z l =>
  p M z (match l with | x::y::r => y::x::r | r => r)
def rotate (p : Column) : Column := fun M z l =>
  p M z (match l with | x::y::w::r => y::w::x::r | r => r)

end
end Census
