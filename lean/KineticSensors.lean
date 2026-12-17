import KineticCapital

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Sensors_distance : Built (@TreeColors.Sensors.distance) (10000000000000000) := by
  apply Built.grow
  · let h4 := ((Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.bool.localize (fun _ : Unit => digit 0))).list
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h12 := (Area.nat.localize h8.plus).arr (Area.bool.localize h8.plus)
    let h17 := h12.here
    let h25 := h12.lam (((h17.call (((h6.here).down h8).down h12)).is (h17.call ((h8.here).down h12))).neg)
    exact Live.close (h4.lam (h6.lam (h8.lam (((Live.sim_Lot_tally h12).call (((h4.here).down h6).down h8)).call h25))))
  decide

theorem Built.sim_Sensors_same : Built (@TreeColors.Sensors.same) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h8 := Area.bool.localize h5.plus
    let h10 := ((Area.nat.localize h5.plus).arr h8).arr h8
    let h11 := h10.here
    let h17 := ((Built.sim_Suite_Allowed.localize h10.plus).call ((((h1.here).down h3).down h5).down h10)).call h11
    let h18 := Area.nat.localize h10.plus
    let h20 := h11.down h18
    let h21 := Built.testBit.localize h18.plus
    let h23 := (Built.add.localize h18.plus).call (h18.here)
    let h34 := h20.call (h21.call (h23.call (((h5.here).down h10).down h18)))
    let h37 := h17.imp (h18.every ((h20.call (h21.call (h23.call ((((h3.here).down h5).down h10).down h18)))).is h34))
    exact Live.close (h1.lam (h3.lam (h5.lam (h10.every h37))))
  decide

theorem Built.sim_Sensors_reliable : Built (@TreeColors.Sensors.reliable) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := ((Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)).list
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h18 := ((h6.here).down h8).down h10
    let h20 := (h8.here).down h10
    let h22 := (((Built.sim_Sensors_distance.localize h10.plus).call h18).call h20).call h11
    let h23 := ((Built.mul.localize h10.plus).call (Live.nat 2 h10.plus)).call h22
    let h29 := (Live.length ((Area.nat.localize h10.plus).arr (Area.bool.localize h10.plus))).call h18
    let h36 := ((Built.sim_Sensors_same.localize h10.plus).call ((((h1.here).down h6).down h8).down h10)).call h20
    let h41 := h6.lam (h8.every (h10.every ((((Built.upto.localize h10.plus).call h23).call h29).imp (h36.call h11))))
    exact Live.close (h1.lam h41)
  decide

theorem Built.sim_Sensors_size : Built (@TreeColors.Sensors.size) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h9 := ((Area.nat.localize h4.plus).arr (Area.bool.localize h4.plus)).list
    let h10 := h9.here
    let h21 := (h4.here).down h9
    let h22 := ((Live.length ((Area.nat.localize h9.plus).arr (Area.bool.localize h9.plus))).call h10).is h21
    let h23 := (((Built.sim_Sensors_reliable.localize h9.plus).call (((h1.here).down h4).down h9)).call h10).and h22
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call (h4.lam (h9.any h23))))
  decide

theorem Built.sim_fiftyFirstEntry : Built (@TreeColors.fiftyFirstEntry) (1000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftiethEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Sensors_size.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 528 in
theorem victory51 : 2^TreeColors.fiftyFirstEntry < capacitor :=
  affordable Built.sim_fiftyFirstEntry (q:=264) (by decide) (by decide)

end
end Kinetic
