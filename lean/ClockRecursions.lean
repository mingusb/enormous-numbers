import ClockCalls

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

universe u

def direct {X : Type u} (a : X) (f : Nat → X → X) :=
  Nat.rec (motive := fun _ => X) a f

def sweep {X : Type u} (a : X) (f : Nat → (Nat → X) → X) :=
  Nat.rec (motive := fun _ => Nat → X) (fun _ => a)
    (fun k t j => @ite X (j = Nat.succ k) (propDecidable _) (f k t) (t j))

def diagonal {X : Type u} (a : X) (f : Nat → (Nat → X) → X) (n : Nat) :=
  sweep a f n n

theorem directEq (X : Type u) : @direct X = @loop X := by
  funext a f n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop, ← ih]
    rfl

theorem sweepEq {X : Type u} (a : X) (f : Nat → (Nat → X) → X) (n j : Nat) :
    sweep a f n j = if _ : j ≤ n then earlier a f j else a := by
  induction n generalizing j with
  | zero =>
    change a = _
    split
    · have : j = 0 := by omega
      rw [this, earlier]
    · rfl
  | succ n ih =>
    change @ite X (j = n+1) (propDecidable _) (f n (sweep a f n)) (sweep a f n j) = _
    by_cases h : j = n+1
    · rw [ite_eq_left h, h, dite_eq_left (Nat.le_refl _), earlier]
      exact congrArg (f n) (funext ih)
    · rw [ite_eq_right h, ih]
      split <;> split <;> first | rfl | omega

theorem diagonalEq (X : Type u) : @diagonal X = @earlier X := by
  funext a f n
  rw [diagonal, sweepEq, dite_eq_left (Nat.le_refl _)]

end
end ReturnLaw.Transfer
