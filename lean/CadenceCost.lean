import CadenceRank

namespace Cadence
open Classical
noncomputable section


open TreeColors Chime TreeColors.ArrowRows TreeColors.Summit
attribute [local irreducible] Summit.count rank92 rank93 rank94 ArrowRows.step repeatOp
  PlotScale.unit Kinetic.pulse Kinetic.heat Kinetic.capacitor

theorem oldAt {x y} (w : fits x y) :
    2^(step (Summit.count rank94) x) < height Kinetic.pulse y := by
  have hi := secondLifts _ _ (rowSpeed rank93) clockFast catches _ _ w.1 w.2
  have sz := secondRises.preserves (rowSpeed rank93) x w.1
  have a := Nat.le_trans hi (ticks _)
  have h := w.1
  have u := report (by omega) a (Nat.le_trans (show x ≤ _ from Nat.le_trans
    (Nat.le_mul_of_pos_left x (by decide : 0 < 2)) (Nat.le_of_lt sz)) a)
  unfold step at u ⊢
  rw [Summit.count,rank94]
  unfold step
  exact u

theorem speed : fast (height Kinetic.pulse) := by
  intro x h
  have t := Nat.lt_trans Nat.lt_two_pow_self (oldAt (x:=x) ⟨h,Nat.le_refl _⟩)
  exact Nat.lt_trans (rowDoubles rank94 h) t

theorem tall : under (step (Summit.count rank94)) (height Kinetic.pulse) :=
  fun _ _ h g => Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self (oldAt ⟨h,g⟩))

theorem newAt {x y} (w : fits x y) :
    2^(step (Summit.count (flight (step (Summit.count rank94)))) x) <
      heightAt Kinetic.pulse y := by
  have hi := carries _ _ (rowSpeed rank94) speed tall _ _ w.1 w.2
  have sz := takesOff.preserves (rowSpeed rank94) x w.1
  have a := Nat.le_trans hi (ticks _)
  have h := w.1
  have u := report (by omega) a (Nat.le_trans (show x ≤ _ from Nat.le_trans
    (Nat.le_mul_of_pos_left x (by decide : 0 < 2)) (Nat.le_of_lt sz)) a)
  unfold step at u ⊢
  rw [Summit.count]
  exact u

end
end Cadence
