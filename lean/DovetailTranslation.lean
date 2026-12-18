import DovetailLiterals
import FusionChemistry

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! The first reference to any operations from the population experiment.
These lemmas compare dynamic casts on the stack and value tests in the
experiment. In particular there is no assumption that two representations
of a chosen object have the same value. -/

open Fusion.Dot

@[simp] theorem opened {A : Index} {Z : Type u} (x : A) (d : Z) (f : A → Z) :
    accept A (point x) d f = f x := by simp [accept]

theorem sameRead (A : Index) (d : Message) (k : A → Message) :
    accept A d blank k = Fusion.ifPoint A d k := by
  unfold Fusion.ifPoint
  split
  next h =>
    conv => lhs; arg 2; rw [← choose_spec h]
    exact opened _ _ _
  next h =>
    cases d with
    | point x =>
      rw [accept]
      split
      next e => cases e; exact False.elim (h ⟨x,rfl⟩)
      rfl
    | _ => rfl

theorem act {A B : Index} (f : A → B) (x : Message) :
    evalAt A B (point f) x = Fusion.ifPoint A x fun v => point (f v) := by
  rw [evalAt,opened,sameRead]

theorem actPoint {A B : Index} (x : A) (u : Message) :
    evalAt A B u (point x) = Fusion.ifPoint (A → B) u fun g => point (g x) := by
  unfold evalAt
  simp only [opened]
  exact sameRead _ _ _

theorem bodyPair (f : Message → Message → Message) (x y : Message) :
    byPair f (pair x y) = f x y := rfl

theorem bindMap (A B : Index) (p : Message → Message) :
    realize A B p = Fusion.ifMap A B (fun a => p (point a)) := rfl

theorem fieldAt (a : Fusion.Particle) (s : Fusion.Samples) (i : Nat) :
    typeOr (ULift.{8} Unit) (a (putCount i :: s)) = Fusion.fiber a s i := by
  unfold Fusion.fiber
  change typeOr _ (a (Fusion.natural i :: s)) = _
  cases a (Fusion.natural i :: s) <;> rfl

theorem view (A : Nat → Index) (f i : Message) :
    sectionAt A f i = Fusion.ifPoint ((n : Nat) → A n) f fun g =>
      Fusion.ifPoint Count i fun t => point (g t.down) := by
  simp only [sectionAt,sameRead]

end
end Dovetail.Code
