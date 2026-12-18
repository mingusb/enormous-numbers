import Init

/-! The material in the interaction system. A particle responds to a
list of samples. A sample may be a space, a point in a space, an
ordered pair of samples or a blank. No decoding of programs is used. -/

namespace Fusion
open Classical
noncomputable section

inductive Dot where
  | blank
  | space (A : Type 8)
  | point {A : Type 8} (a : A)
  | pair (x y : Dot)

abbrev Samples := List Dot
abbrev Particle := Samples → Dot
abbrev Reaction := Particle → Particle → Particle
abbrev Rate := Nat → Nat

def one (x : Dot) : Particle := fun _ => x
def emit (x : Dot) : Reaction := fun _ _ => one x
def touch (u : Dot → Dot) : Reaction := fun f _ s => u (f s)
def cross (u : Dot → Dot → Dot) : Reaction := fun f g s => u (f s) (g s)

def ifPoint (A : Type 8) (d : Dot) (f : A → Dot) : Dot :=
  if h : ∃ x : A, Dot.point x = d then f (choose h) else .blank

def ifMap (A B : Type 8) (p : A → Dot) : Dot :=
  if h : ∃ f : A → B, ∀ x, Dot.point (f x) = p x then
    .point (choose h)
  else .blank

def first : Reaction := fun _ _ s => s.headD .blank
def shift : Reaction := fun f _ s => f s.tail
def bind : Reaction := fun f g s =>
  match f s with
  | .pair (.space A) (.space B) => ifMap A B (fun a => g (.point a :: s))
  | _ => .blank

def arrows : Dot → Dot → Dot
  | .space A, .space B => .space (A → B)
  | _, _ => .blank

def evaluate : Dot → Dot → Dot
  | .pair (.space B) f, .point (A:=A) x => ifPoint (A → B) f fun g => .point (g x)
  | _, _ => .blank

abbrev Ground (X : Type) := ULift.{8} X
def natural (x : Nat) := Dot.point (ULift.up.{8} x)
def truth (p : Prop) := Dot.point (ULift.up.{8} p)
def fixed (x : Nat → Nat) := Dot.point (fun n : Ground Nat => ULift.up.{8} (x n.down))

def inverseTest (d : Dot) := truth (d ≠ truth True)
def same (a b : Dot) := truth (a = b)
def decideAt : Dot → Dot → Dot
  | a, .pair u v => if a = truth True then u else v
  | _, _ => .blank

def every : Reaction := fun f g s =>
  match f s with
  | .space A => truth (∀ x : A, g (.point x :: s) = truth True)
  | _ => .blank

def singleton : Reaction := fun f g s =>
  match f s with
  | .space A =>
    if h : ∃ x : A, g (.point x :: s) = truth True then .point (choose h)
    else .blank
  | _ => .blank

def basic : List Reaction :=
  [first, shift, cross Dot.pair, cross arrows, cross evaluate, bind,
   emit (.space (Ground Nat)), emit (.space (Ground Prop)),
   emit (natural 0), emit (fixed Nat.succ), emit (truth True),
   touch inverseTest, cross same, cross decideAt, every, singleton]

end
end Fusion
