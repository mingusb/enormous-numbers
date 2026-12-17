import CensusLights
import CensusWindow

namespace TreeColors
noncomputable section
namespace Summit
open ArrowRows

attribute [local irreducible] count rank92 ArrowRows.step repeatOp PlotScale.unit
    Kinetic.pulse Kinetic.heat Kinetic.capacitor

theorem affordableRow {x k} (w : fits x (Kinetic.pulse k)) (hk : 4 ≤ k) :
    fits (step (count rank92) x) (Kinetic.pulse (k+2)) := by
  have d := rowDoubles rank92 w.1
  have h := w.1
  have t := Kinetic.lowerBulbs x h
  have s := Kinetic.window hk (Nat.zero_le _) w.2
  exact ⟨by omega,Nat.le_trans (Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self t)) s⟩

theorem manyRows {x} (w : fits x (Kinetic.pulse 64)) (i : Nat) :
    fits (repeatOp (step (count rank92)) i x) (Kinetic.pulse (64+2*i)) := by
  induction i with
  | zero =>
    rw [repeatOp]
    exact w
  | succ i ih =>
    rw [repeatOp,Nat.mul_succ,← Nat.add_assoc]
    exact affordableRow ih (by omega)

theorem boundedClock {x} (w : fits x (Kinetic.pulse 64)) :
    64+2*x+2 ≤ Kinetic.pulse (Kinetic.pulse 64) := by
  have e := Kinetic.triples (k:=64) (by decide)
  have a := w.1
  have b := w.2
  exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) e)) (Kinetic.charged (by omega))

theorem measured {x} (w : fits x (Kinetic.pulse 64)) :
    2^(step (count rank93) x) < Kinetic.pulse (Kinetic.pulse (Kinetic.pulse 64)) := by
  have r : rank93 x ≤ Kinetic.pulse (64+2*x) := (manyRows w x).2
  have b := Nat.le_trans w.2 (Kinetic.charged (Nat.le_add_right 64 (2*x)))
  have e := Kinetic.window (by omega) r b
  have t := Kinetic.upperBulbs (rank93 x) x
  have u := Nat.lt_of_lt_of_le t (Nat.le_trans e (Kinetic.charged (boundedClock w)))
  unfold step at u ⊢
  rw [count]
  exact u

end Summit
end
end TreeColors
