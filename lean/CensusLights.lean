import CensusRate

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
section
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.uniformStage : Built (TreeColors.ArrowRows.step (TreeColors.Summit.count (fun n => TreeColors.Altitude.scale (2^TreeColors.Parcels.run n) n))) (10^109) := by
  apply Built.grow
  · let h3 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h3.here
    let h10 := (Built.sim_Parcels_run.localize h3.plus).call h4
    let h11 := ((Built.power.localize h3.plus).call (Live.nat 2 h3.plus)).call h10
    let h14 := h3.lam (((Built.sim_Altitude_scale.localize h3.plus).call h11).call h4)
    let h15 := (Built.sim_Summit_count.localize (fun _ : Unit => digit 0)).call h14
    exact Live.close ((Built.sim_ArrowRows_step.localize (fun _ : Unit => digit 0)).call h15)
  decide


end
open TreeColors ArrowRows Summit
attribute [local irreducible] Summit.count Summit.rank92 Altitude.scale
    Parcels.run heat TreeColors.repeatOp PlotScale.unit

theorem lights {z n} (h : Built (α:=Nat) z n) : 2^z < heat n := by
  exact Trace.lamp (k:=z) (n:=n) h

theorem litNat (x : Nat) : Built x x := Routed.nat x _

theorem lowerBulbs (x) (h : 256 ≤ x) :
    2^(ArrowRows.step (Summit.count rank92) x) < heat (10^110 + x) := by
  have t := lights (Built.uniformStage.ap (litNat x))
  have w : fits x x := ⟨h,Nat.le_refl _⟩
  have a := Nat.pow_le_pow_right (n:=2) (by decide) (reps w (row92 w))
  exact Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le t (later (by omega)))

theorem upperBulbs (d x : Nat) :
    2^(ArrowRows.step (Altitude.scale d) x) < heat (10^110 + d + x) := by
  have t := lights ((Built.sim_ArrowRows_step.ap
    (Built.sim_Altitude_scale.ap (litNat d))).ap (litNat x))

  exact Nat.lt_of_lt_of_le t (later (by omega))

end
end Kinetic
