import CaucusSeats

/-! A dossier is read by asking for the value at a binary path.
Its occupied paths form a finite complete prefix code. -/
namespace Caucus
open Classical
noncomputable section

abbrev Gift.{i} := (A : Type i) × A
abbrev Token := Nat × Gift.{4}
abbrev Index := List Bool → Option Token

def atRoot (a : Token) : Index
  | [] => some a
  | _::_ => none

def divide (x y : Index) : Index
  | [] => none
  | false::s => x s
  | true::s => y s

inductive valid : Index → Prop where
  | one (a) : valid (atRoot a)
  | two {p q} : valid p → valid q → valid (divide p q)

abbrev Dossier := {x // valid x}

def code (a : Token) : Dossier := ⟨_,.one a⟩
def bond (p q : Dossier) : Dossier := ⟨_,.two p.property q.property⟩

abbrev gift.{i} {A : Type i} (x : A) : Gift.{i} := ⟨A,x⟩

def base (v : Gift.{0}) := code (0,gift (ULift.up.{4} v))
def next (v : Gift.{1}) := code (1,gift (ULift.up.{4} v))
def high (v : Gift.{2}) := code (2,gift (ULift.up.{4} v))
def top (v : Gift.{3}) := code (3,gift (ULift.up.{4} v))
def apex {A : Type 4} (a : A) := code (4,gift a)
def mark (i : Nat) := base (gift i)

abbrev Role := Option (Bool × Bool)
def roles : List Role := [none,some (false,false),some (false,true),some (true,false),some (true,true)]
abbrev Profile := Role → Dossier
abbrev Vote := Profile → Prop

end
end Caucus
