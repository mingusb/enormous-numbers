import KineticClause
import KineticNotations

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_thirteenthEntry : Built (@TreeColors.thirteenthEntry) (10000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twelfthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((((Built.sim_Blocks_run.localize (fun _ : Unit => digit 0)).call h2).call h2).call h2)
  decide

theorem Built.sim_fourteenthEntry : Built (@TreeColors.fourteenthEntry) (100000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirteenthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Duet_longest.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_fifteenthEntry : Built (@TreeColors.fifteenthEntry) (1000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fourteenthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Radix_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory15 : 2^TreeColors.fifteenthEntry < capacitor :=
  affordable Built.sim_fifteenthEntry (q:=120) (by decide) (by decide)

end
end Kinetic
