import FusionRepetition

namespace Fusion
open TreeColors
noncomputable section

attribute [local irreducible] TreeColors.hundredFourthEntry TreeColors.hundredFifthEntry
  scale patterns medium runAt Canopy.fuel Canopy.reserve

variable {x y n k m j : Nat} {f : Rate}

theorem usable (s : Source f k) (h : k ≤ stepLimit) : available f := s.weaken h

theorem Path.advance (p : Path n k x) (u : available f) (h : j ≤ x) :
    Path n (k+1) (f j) :=
  p.move u h (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self))

theorem Path.forward (p : Path n k x) (u : available f) (d : Nat) :
    Path n (k+d) (repeatOp f d x) := by
  induction d with
  | zero => exact p
  | succ d ih => rw [repeatOp];exact ih.advance u (Nat.le_refl _)

theorem raiseOrigin (s : Source (fun _ : Nat => x) k) (h : k ≤ stepLimit) :
    2^(patterns medium + x) < scale := by
  have u := (Path.begin (s:=patterns medium) 0 (Nat.zero_le _)).move
    (usable s h) (Nat.le_refl _) (Nat.le_refl _)
  exact launch u (Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 48) (Nat.le_add_left _ _)) atBirth)

theorem magnitude : 2^(patterns medium + hundredFourthEntry) < scale :=
  raiseOrigin Bridge.constantValue (by unfold stepLimit;decide)

theorem room : hundredFourthEntry+1 ≤ scale :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self) magnitude

theorem decimalReaction : available (fun n : Nat => 10^n) :=
  usable Bridge.decimalReady (by unfold stepLimit;decide)

theorem Path.decimals (p : Path scale k y) (h : k+1 ≤ scale) (a : x ≤ scale) :
    (x+1) * (10^y+1) < hundredFifthEntry := by
  have z := shield (p.move decimalReaction (Nat.le_refl _) (Nat.le_refl _)) h
  rw [Nat.pow_add] at z
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (show x+1 ≤ 2^scale from Nat.lt_of_le_of_lt a Nat.lt_two_pow_self)
    (show 10^y+1 ≤ 2^(10^y) from Nat.lt_two_pow_self)) z

theorem amplify (u : available f) (a : x+1 ≤ scale) :
    (x+1) * (10^(repeatOp f x x)+1) < hundredFifthEntry :=
  (Path.forward (Path.begin x (Nat.le_of_succ_le a)) u x).decimals
    (by rw [Nat.zero_add];exact a) (Nat.le_of_succ_le a)

end
end Fusion
