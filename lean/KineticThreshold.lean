import KineticPipelines

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Threshold_gate : Built (@TreeColors.Threshold.gate) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := ((Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)).arr (Area.int.localize h1.plus)
    let h11 := (Area.nat.localize h7.plus).arr (Area.bool.localize h7.plus)
    let h12 := h11.here
    let h19 := ((h7.here).down h11).call h12
    let h22 := (Built.sim_Int_ofNat.localize h11.plus).call (Live.nat 0 h11.plus)
    let h24 := h11.lam (((h12.call (((h1.here).down h7).down h11)).is (Built.b1.localize h11.plus)).ite h19 h22)
    exact Live.close (h1.lam (h7.lam h24))
  decide

theorem Built.sim_Threshold_Poly : Built (@TreeColors.Threshold.Poly) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := ((Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)).arr (Area.int.localize h1.plus)
    let h9 := Area.nat.localize h7.plus
    let h14 := Area.prop.localize h7.plus
    let h16 := h9.arr (((h9.arr (Area.bool.localize h7.plus)).arr (Area.int.localize h7.plus)).arr h14)
    let h17 := h16.here
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.here
    let h20 := Area.int.localize h18.plus
    let h22 := h17.down h18
    let h28 := (Area.nat.localize h20.plus).arr (Area.bool.localize h20.plus)
    let h29 := h28.here
    let h34 := h18.every (h20.every (((h22.down h20).call (h19.down h20)).call (h28.lam ((h20.here).down h28))))
    let h38 := ((Area.nat.localize h18.plus).arr (Area.bool.localize h18.plus)).arr h20
    let h39 := h38.here
    let h40 := Area.nat.localize h38.plus
    let h44 := (h40.arr (Area.bool.localize h38.plus)).arr (Area.int.localize h38.plus)
    let h45 := h44.here
    let h46 := h22.down h38
    let h48 := h19.down h38
    let h50 := (h46.down h44).call (h48.down h44)
    let h51 := h39.down h44
    let h56 := (Area.nat.localize h44.plus).arr (Area.bool.localize h44.plus)
    let h57 := h56.here
    let h64 := ((Built.int_add.localize h56.plus).call ((h51.down h56).call h57)).call ((h45.down h56).call h57)
    let h71 := h18.every (h38.every (h44.every ((h50.call h51).imp ((h50.call h45).imp (h50.call (h56.lam h64))))))
    let h73 := h46.down h40
    let h74 := h48.down h40
    let h76 := h39.down h40
    let h85 := ((Built.sim_Threshold_gate.localize h40.plus).call (h40.here)).call h76
    let h86 := (h73.call (((Built.add.localize h40.plus).call h74).call (Live.nat 1 h40.plus))).call h85
    let h95 := (h17.call (((h1.here).down h7).down h16)).call ((h7.here).down h16)
    let h98 := h34.imp (h71.imp ((h18.every (h38.every (h40.every (((h73.call h74).call h76).imp h86)))).imp h95))
    refine Live.close (Live.congr (h1.lam (h7.lam (h16.every h98))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Threshold.Poly) (@TreeColors.Threshold.Poly.const) (@TreeColors.Threshold.Poly.plus)
        (@TreeColors.Threshold.Poly.times)
    intro m r h0 h1 h2
    induction m with
    | @const x0 x1 => exact h0 x0 x1
    | @plus x0 x1 x2 _x3 _x4 ih0 ih1 => exact h1 x0 x1 x2 ih0 ih1
    | @times x0 x1 x2 _x3 ih0 => exact h2 x0 x1 x2 ih0
  decide

theorem Built.sim_Threshold_sign : Built (@TreeColors.Threshold.sign) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.bool.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h4 := h3.here
    let h8 := Built.int_less.localize h3.plus
    let h11 := (Built.sim_Int_ofNat.localize h3.plus).call (Live.nat 0 h3.plus)
    let h15 := (h8.call h4).call h11
    let h18 := h1.lam (h3.lam ((((h1.here).down h3).is (Built.b1.localize h3.plus)).ite ((h8.call h11).call h4) h15))
    exact Live.close h18
  decide

theorem Built.sim_Threshold_Realizes : Built (@TreeColors.Threshold.Realizes) (1000000000000000) := by
  apply Built.grow
  · let h2 := Area.bool.localize (fun _ : Unit => digit 0)
    let h4 := ((Area.nat.localize (fun _ : Unit => digit 0)).arr h2).arr h2
    let h6 := Area.nat.localize h4.plus
    let h12 := ((Area.nat.localize h6.plus).arr (Area.bool.localize h6.plus)).arr (Area.int.localize h6.plus)
    let h13 := h12.here
    let h20 := (Area.nat.localize h12.plus).arr (Area.bool.localize h12.plus)
    let h21 := h20.here
    let h27 := (Built.sim_Threshold_sign.localize h20.plus).call (((((h4.here).down h6).down h12).down h20).call h21)
    let h31 := h20.every (h27.call ((h13.down h20).call h21))
    let h33 := h12.any ((((Built.sim_Threshold_Poly.localize h12.plus).call ((h6.here).down h12)).call h13).and h31)
    exact Live.close (h4.lam (h6.lam h33))
  decide

theorem Built.sim_Threshold_Score : Built (@TreeColors.Threshold.Score) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h9 := ((h1.here).down h3).down h5
    let h11 := (h3.here).down h5
    let h14 := Area.bool.localize h5.plus
    let h16 := ((Area.nat.localize h5.plus).arr h14).arr h14
    let h17 := h16.here
    let h23 := (((Built.sim_Scan_Computes.localize h16.plus).call (h9.down h16)).call (h11.down h16)).call h17
    let h26 := (h5.here).down h16
    let h28 := Area.nat.localize h16.plus
    let h29 := h28.here
    let h37 := ((Built.upto.localize h28.plus).call (h26.down h28)).call h29
    let h39 := h28.every ((((Built.sim_Threshold_Realizes.localize h28.plus).call (h17.down h28)).call h29).imp h37)
    let h42 := h16.any (h23.and ((((Built.sim_Threshold_Realizes.localize h16.plus).call h17).call h26).and h39))
    exact Live.close (h1.lam (h3.lam (h5.lam ((((Built.sim_Scan_Size.localize h5.plus).call h9).call h11).and h42))))
  decide

theorem Built.sim_Threshold_run : Built (@TreeColors.Threshold.run) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.sim_Scan_Box.localize h4.plus
    let h12 := ((Built.sim_Threshold_Score.localize h6.plus).call (((h1.here).down h4).down h6)).call (h6.here)
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam (h6.any (h12.call ((h4.here).down h6))))))
  decide

theorem Built.sim_thirtySixthEntry : Built (@TreeColors.thirtySixthEntry) (1000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtyFifthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Threshold_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory36 : 2^TreeColors.thirtySixthEntry < capacitor :=
  affordable Built.sim_thirtySixthEntry (q:=204) (by decide) (by decide)

end
end Kinetic
