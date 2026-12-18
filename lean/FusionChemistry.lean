import FusionSpaces
import FusionShapes
import FusionSamples
import FusionKinetics

/-! The medium is fixed before measuring any population. Each
channel contributes a product for every ordered encounter. -/

namespace Fusion
open Classical
noncomputable section

def repeatAt (f : Nat → Dot → Dot) (a : Dot) : Nat → Dot
  | 0 => a
  | i+1 => f i (repeatAt f a i)

def cycle : Reaction := fun a b s =>
  match a s with
  | .pair d i => ifPoint (Ground Nat) i fun n =>
      repeatAt (fun k x => b (x :: natural k :: s)) d n.down
  | _ => .blank

def onSpace (f : (A : Type 8) → Dot) : Reaction := touch fun
  | .space A => f A
  | _ => .blank
def onPair (f : (A B : Type 8) → Dot) : Reaction := cross fun
  | .space A, .space B => f A B
  | _, _ => .blank

def chainsKit : List Reaction :=
  [onSpace fun A => .point (fun l : List A => ULift.up.{8} l.length),
   onSpace fun A => .point (fun l r : List A => l ++ r),
   onSpace fun A => .point (fun x (l : List A) => ULift.up.{8} (x ∈ l)),
   onSpace fun A => .point (fun (l : List A) (i : Ground Nat) (x : A) =>
       (l[i.down]?).getD x),
   onSpace fun A => .point (fun (p : A → Ground Prop) (l : List A) =>
       l.filter (fun x => decide (p x).down)),
   onPair fun A B => .point (fun f => @List.map A B f),
   onPair fun A B => .point (fun f => @List.flatMap A B f)]

def arithmetic : List Reaction :=
  [prepared Nat.add, prepared Nat.sub, prepared Nat.mul, prepared Nat.div,
   prepared Nat.mod, prepared Nat.pow, prepared (min : Nat → Nat → Nat),
   prepared (max : Nat → Nat → Nat),
   prepared (fun a b : Nat => a ≤ b), prepared (fun a b : Nat => a < b),
   prepared List.range, prepared (fun p : Prop => decide p),
   stock Bool, prepared false, prepared true]

def pureSamples : List Reaction :=
  [prepared (vial ()), prepared (vial false), prepared (vial true),
   prepared (vial True), prepared (vial False), prepared (@vial Nat),
   prepared (vial Prop), prepared (vial Unit), prepared (vial Bool),
   prepared (vial Nat), prepared (vial Int)]

def recipes : List (List Reaction) :=
  [basic,structures,shapes,[cycle],chainsKit,arithmetic,pureSamples] ++ strata

def medium := recipes.flatten
def amountOfMatter := volume medium

end
end Fusion
