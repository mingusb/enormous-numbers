import ColorVectors
import ColorScale

/- The count of rounds in the vector game beats an arrow expression
involving almost as many arrows as there are coordinates. -/
namespace TreeColors
noncomputable section
namespace Vectors

theorem scale {a : Nat} (ha : 4 ≤ a) (r s : Nat) :
    ∀ x y, x ≤ y → a ≤ y → arrows a r x ≤ finish (s+r+2) y := by
  induction r with
  | zero =>
    intro x y l w
    exact Nat.le_trans (Nat.mul_le_mul w l)
      (Nat.le_trans (squareBound y (Nat.le_trans ha w)) (grows s y))
  | succ r ih =>
    intro x y l w
    have g := grows (s+r)
    have p := compareRepeats g ih (show 1 ≤ y by omega) w x
    rw [arrows,finish]
    exact Nat.le_trans p (longer g y (show x ≤ y+1 by omega))

theorem surplus (r s n : Nat) (h : 4 ≤ n) :
    arrows n (r+1) n < run (s+r+3) n := by
  let t := repeatOp (finish (s+r+2)) n n
  have g := grows (s+r)
  have a : arrows n (r+1) n ≤ t :=
    compareRepeats g (scale h r s) (by omega : 1 ≤ n) (Nat.le_refl n) n
  have b : n ≤ t := longer g n (Nat.zero_le n)
  have c : t+t+1 ≤ finish (s+r+3) n := by
    rw [finish]
    exact double (s+r+1) t
  have e := lower (s+r+3) n
  omega

theorem above (n : Nat) (h : 4 ≤ n) : arrows n (n-2) n < run n n := by
  have e := surplus (n-3) 0 n h
  rw [show 0+(n-3)+3 = n by omega,show n-3+1 = n-2 by omega] at e
  exact e

end Vectors

theorem fourthScale :
    arrows thirdEntry (thirdEntry-2) thirdEntry < fourthEntry :=
  Vectors.above _ thirdLarge

end
end TreeColors
