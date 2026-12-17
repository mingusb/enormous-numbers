import ChimeHierarchy

namespace Chime
open TreeColors
noncomputable section

open ArrowRows Summit
attribute [local irreducible] Summit.count rank92 ArrowRows.step repeatOp PlotScale.unit
    Kinetic.pulse Kinetic.heat Kinetic.capacitor

theorem ticks (k) : k ≤ Kinetic.pulse k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.lt_of_le_of_lt ih (Kinetic.clock k)

theorem clockLead {x} (h : 256 ≤ x) : 3*x+2 < Kinetic.pulse x := by
  cases x with
  | zero => omega
  | succ y =>
    have v := ticks y
    have a := Nat.mul_le_mul_right (Kinetic.pulse y) (by omega : 4 ≤ Kinetic.pulse y)
    have t := squareBound (Kinetic.pulse y) (by omega)
    have q := Kinetic.gain y
    omega

theorem clockFast : fast (twice Kinetic.pulse) := by
  intro x h
  have u := clockLead h
  unfold twice
  exact Nat.lt_of_lt_of_le (by omega) (ticks _)

theorem repeatCost {x} (h : 256 ≤ x) (i : Nat) :
    fits (repeatOp (step (Summit.count rank92)) i x) (Kinetic.pulse (x+2*i)) := by
  induction i with
  | zero =>
    rw [repeatOp,Nat.mul_zero,Nat.add_zero]
    exact ⟨h,ticks x⟩
  | succ i ih =>
    rw [repeatOp,Nat.mul_succ,← Nat.add_assoc]
    exact affordableRow ih (by omega)

theorem report {x r k} (a : 4 ≤ k) (u : r ≤ Kinetic.pulse k) (v : x ≤ Kinetic.pulse k) :
    2^(step (Altitude.scale r) x) < Kinetic.pulse (k+2) :=
  Nat.lt_of_lt_of_le (Kinetic.upperBulbs r x) (Kinetic.window a u v)

theorem catches : under (step (Summit.count rank93)) (twice Kinetic.pulse) := by
  intro x y h g
  have r := repeatCost h x
  have u : rank93 x ≤ Kinetic.pulse (x+2*x) := r.2
  have v := Nat.le_trans (ticks x) (Kinetic.charged (Nat.le_add_right x (2*x)))
  have z := report (by omega) u v
  have t := clockLead (Nat.le_trans h g)
  have a := Nat.le_trans (Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self z))
    (Kinetic.charged (show x+2*x+2 ≤ Kinetic.pulse y from by omega))
  unfold step at a ⊢
  rw [Summit.count]
  exact a

theorem rowSpeed (a : Rate) : fast (step (Summit.count a)) := fun _ => rowDoubles a

theorem winsAt {x} (w : fits x ninetyThirdEntry) :
    2^(step (Summit.count (second (step (Summit.count rank93)))) x) < delay := by
  have hi := secondLifts _ _ (rowSpeed rank93) clockFast catches _ _ w.1 w.2
  have sz := secondRises.preserves (rowSpeed rank93) x w.1
  have a := Nat.le_trans hi (ticks _)
  have h := w.1
  have u := report (by omega) a (Nat.le_trans (show x ≤ _ from Nat.le_trans
    (Nat.le_mul_of_pos_left x (by decide : 0 < 2)) (Nat.le_of_lt sz)) a)
  unfold step at u ⊢
  rw [Summit.count]
  exact u

end
end Chime
