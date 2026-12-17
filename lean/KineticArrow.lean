import KineticComplete

/-! These calibrations enter the comparison only. All the state variables
of the exclusion system were fixed in KineticLine, with no archive imports. -/
namespace TreeColors
noncomputable section
namespace Summit
open Altitude ArrowRows

/-- Convert the previous complete arrow row into an index of the scale. -/
def rank92 (x : Nat) := scale (2 ^ step (count rank91) x) x

theorem scaleIndex (d) {x} (h : 256 ≤ x) : d < scale d x := by
  induction d with
  | zero => exact Nat.lt_trans (Nat.lt_of_lt_of_le (by decide) h) ((regular 0).1 x (by omega))
  | succ d ih => exact Nat.lt_of_le_of_lt ih (scaleRises d h)

theorem indexUnder (a : Rate) {x} (h : 256 ≤ x) : a x < step (count a) x := by
  have w := Stair.iterUp (Stair.grows 0) (Nat.le_trans (by decide) h : 4 ≤ x) (count a x)
  exact Nat.lt_of_lt_of_le (scaleIndex _ h) (Nat.le_trans (Nat.le_add_left _ _) w)

theorem beyond92 {x} (h : 256 ≤ x) :
    step (count rank91) x < rank92 x :=
  Nat.lt_trans Nat.lt_two_pow_self (scaleIndex _ h)

theorem higher92 : Higher rank91 rank92 := by
  intro x h
  have u : 2 * rank91 x < 2^(rank91 x+1) := by
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by decide)
  exact Nat.lt_trans (Nat.lt_of_lt_of_le u
    (Nat.pow_le_pow_right (n:=2) (by decide) (indexUnder rank91 h))) (scaleIndex _ h)

theorem row92 : shadows (count rank92) (count (fun n => scale (2^Parcels.run n) n)) := by
  intro x n w
  have h := Nat.le_trans w.1 w.2
  have j := (transfer floor91 w).2
  have z : rank92 x ≤ scale (2^Parcels.run n) n := Nat.le_trans
    (shadowsAt _ w) (ordered h (Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_lt j)))
  exact Nat.le_trans (shadowsAt _ w) (ordered h z)

end Summit
end
end TreeColors
