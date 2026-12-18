import DovetailInversion

/-! Lower bounds only. Each rung replaces its input with the earliest
round in which a prescribed family has settled. The scheduler itself
has no dependency on this construction or on any other record. -/
namespace TreeColors.Horizon
open Dovetail
noncomputable section

def waitFor (n : Nat) := finish (n+1)
def rung := Altitude.tier waitFor
def reach (x : Nat) := rung x x
def rush (x : Nat) := repeatOp Canopy.Witness.K x x
def distance (x : Nat) := reach (rush x)
def span (x : Nat) := 105 * x * 10^(distance x + 1)

theorem extensible {x y : Nat} (h : x ≤ y) : waitFor x ≤ waitFor y := by
  have a := @Dovetail.cutoff (y+1) (finish (y+1)) |>.mp (Nat.le_refl _)
  exact cutoff.mpr ⟨Nat.le_trans (Nat.succ_le_succ h) a.1,fun p g c =>
    a.2 p g (Nat.lt_of_lt_of_le c (Nat.succ_le_succ h))⟩

theorem above (n) : n < waitFor n := width_le _

theorem atLeast (k x : Nat) (h : 0 < x) : waitFor x ≤ rung k x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have q (m : Nat) : x ≤ repeatOp (rung k) m x := by
      induction m with
      | zero => exact Nat.le_refl _
      | succ i w =>
        rw [repeatOp]
        exact Nat.le_trans w (Nat.le_of_lt
          (Nat.lt_of_lt_of_le (above _) (ih _ (Nat.lt_of_lt_of_le h w))))
    suffices p : ∀ m, waitFor x ≤ repeatOp (rung k) (m+1) x by
      cases x with
      | zero => exact False.elim (Nat.lt_irrefl _ h)
      | succ i => exact p i
    intro m
    rw [repeatOp]
    exact Nat.le_trans (extensible (q m)) (ih _ (Nat.lt_of_lt_of_le h (q m)))

theorem level (n) (h : 0 < n) : waitFor n ≤ reach n := atLeast n n h

theorem climb {x : Nat} (e : hundredFourthEntry ≤ x) : x < rush x :=
  Fusion.Bridge.repeated Fusion.Bridge.kGrows e
    (Nat.lt_of_lt_of_le (by decide) (Fusion.Bridge.twoBelow e))

theorem change {x : Nat} (e : hundredFourthEntry ≤ x) : rush x < distance x :=
  Nat.lt_of_lt_of_le (above _) (level _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (climb e)))

theorem coversWait {x : Nat} (e : hundredFourthEntry ≤ x) : waitFor x ≤ distance x :=
  Nat.le_trans (extensible (Nat.le_of_lt (climb e)))
    (level _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (climb e)))

theorem spread {x : Nat} (p : 0 < x) : distance x < span x := by
  have w : distance x < 2^(distance x+1) :=
    Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  exact Nat.lt_of_lt_of_le w (Nat.le_trans (Nat.pow_le_pow_left (by decide) _)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p)))

end
end TreeColors.Horizon
