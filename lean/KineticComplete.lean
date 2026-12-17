import KineticModel
import KineticMeters

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


theorem Built.sim_TypesUp_stage : Built TreeColors.TypesUp.stage (10^43) := by
  let e := fun _ : Unit => digit 0
  let T := Nat → TreeColors.Operator
  let v := consE e T
  let A := fun j : PSigma (fun _ : PSigma (fun _ : Unit => T) => Type) => j.2
  letI za : ∀ i, Code (A i) := fun i => asToken (A i)
  have x : Zone (consE v Type) A 2 := Trace.cells (A:=A) (Trace.var v (fun _ => Type))
  let t := (Routed.var e T).wk Type
  have a := Routed.any (e:=v) (α:=Type) Area.type ((Live.sim_Bracket_presents x).call t.live).routed
  let r := Area.nat.arr Area.nat
  have b := Routed.lam (e:=e) (α:=T) (Area.nat.arr (r.arr r)) a
  exact Built.grow (Built.solve (P:=fun f : T => ∃ A, TreeColors.Bracket.presents A f)
    b TreeColors.Bracket.characterizes) (by decide)

theorem Built.sim_Levels_source91 : Built (@TreeColors.Levels.source91) (100000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source90.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_TypesUp_stage.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_gather.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_growth91 : Built (@TreeColors.Levels.growth91) (1000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source91.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_growth90.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_engine91 : Built (@TreeColors.Levels.engine91) (10000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine90.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_growth91.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control91 : Built (@TreeColors.Levels.control91) (100000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control90.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine91.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Parcels_run : Built (@TreeColors.Parcels.run) (1000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Parcels_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Scales_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control91.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_ninetyFirstEntry : Built (@TreeColors.ninetyFirstEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_ninetiethEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Parcels_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 848 in
theorem victory91 : 2^TreeColors.ninetyFirstEntry < capacitor :=
  affordable Built.sim_ninetyFirstEntry (q:=424) (by decide) (by decide)

end
end Kinetic
