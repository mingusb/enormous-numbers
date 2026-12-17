import KineticArrow

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.bracketed : Built (TreeColors.ArrowRows.step (TreeColors.Summit.count (fun n => TreeColors.Altitude.scale (2^TreeColors.Parcels.run n) n)) TreeColors.ninetyFirstEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h3 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h3.here
    let h10 := (Built.sim_Parcels_run.localize h3.plus).call h4
    let h11 := ((Built.power.localize h3.plus).call (Live.nat 2 h3.plus)).call h10
    let h14 := h3.lam (((Built.sim_Altitude_scale.localize h3.plus).call h11).call h4)
    let h15 := (Built.sim_Summit_count.localize (fun _ : Unit => digit 0)).call h14
    let h17 := Built.sim_ninetyFirstEntry.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_ArrowRows_step.localize (fun _ : Unit => digit 0)).call h15).call h17)
  decide

open TreeColors in
set_option exponentiation.threshold 1024 in
theorem speed :
    2^(ArrowRows.step (Summit.count (fun n => Altitude.scale (2^Parcels.run n) n))
        ninetyFirstEntry) < capacitor :=
  affordable Built.bracketed (q:=450) (by decide) (by decide)
end
end Kinetic
