import FusionAtoms

/-! Spaces of labelled arrangements. The labels and the number of
constituents are independent. Empty label spaces disable a shape.
There is no numerical evaluation or traversal attached to a shape. -/

namespace Fusion
noncomputable section

inductive Shape (A B C D : Type 8) where
  | atom (x : A)
  | pendant (y : B) (s : Shape A B C D)
  | bridge (z : C) (s t : Shape A B C D)
  | spray (w : D) (parts : Nat → Shape A B C D)

def alternative : Dot → Dot → Dot
  | .space A, .space B => .space (Sum A B)
  | _, _ => .blank

def leftIn : Dot → Dot → Dot
  | .point (A:=A) a, .space B => .point (Sum.inl a : Sum A B)
  | _, _ => .blank

def rightIn : Dot → Dot → Dot
  | .space A, .point (A:=B) b => .point (Sum.inr b : Sum A B)
  | _, _ => .blank

def withFour (f : (A B C D : Type 8) → Dot) : Dot → Dot
  | .pair (.pair (.space A) (.space B)) (.pair (.space C) (.space D)) => f A B C D
  | _ => .blank

def shapes : List Reaction :=
  [emit (.space (Ground Empty)), emit (.space (Ground Unit)),
   emit (.point (ULift.up.{8} ())), cross alternative, cross leftIn, cross rightIn,
   touch (withFour fun A B C D => .space (Shape A B C D)),
   touch (withFour fun A B C D => .point (@Shape.atom A B C D)),
   touch (withFour fun A B C D => .point (@Shape.pendant A B C D)),
   touch (withFour fun A B C D => .point (@Shape.bridge A B C D)),
   touch (withFour fun A B C D =>
     .point (fun w (f : Ground Nat → Shape A B C D) =>
       Shape.spray w fun i => f (.up i)))]

end
end Fusion
