import KineticMove

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Relabel_Injects : Built (@TreeColors.Relabel.Injects) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h1.here).down h3
    let h8 := (h5.bounded).arr ((h3.here).bounded)
    let h10 := h5.down h8
    let h11 := h10.bounded
    let h14 := (h10.down h11).bounded
    let h15 := h14.here
    let h17 := ((h8.here).down h11).down h14
    let h18 := (h11.here).down h14
    let h28 := h1.lam (h3.lam (h8.lam (h11.every (h14.every (((h17.call h18).is (h17.call h15)).imp (h18.is h15))))))
    exact Live.close h28
  decide

theorem Built.sim_Relabel_relocation : Built (@TreeColors.Relabel.relocation) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.here
    let h5 := (h1.here).down h3
    let h8 := (h5.bounded).arr (h4.bounded)
    let h10 := h5.down h8
    let h15 := ((h10.bounded).arr (Area.nat.localize h8.plus)).arr (Area.bool.localize h8.plus)
    let h18 := (h4.down h8).down h15
    let h21 := (h18.bounded).arr (Area.nat.localize h15.plus)
    let h24 := (h10.down h15).down h21
    let h27 := (h24.bounded).arr (Area.nat.localize h21.plus)
    let h28 := h27.here
    let h36 := ((h18.down h21).down h27).bounded
    let h37 := h36.here
    let h40 := ((h24.down h27).down h36).bounded
    let h41 := h40.here
    let h48 := h37.down h40
    let h49 := (((((((h8.here).down h15).down h21).down h27).down h36).down h40).call h41).is h48
    let h54 := ((h21.here).down h27).down h36
    let h65 := ((h40.any h49).neg).imp ((Live.nat 0 h36.plus).is (h54.call h37))
    let h66 := (h40.every (h49.imp ((((h28.down h36).down h40).call h41).is ((h54.down h40).call h48)))).and h65
    let h68 := (((((h15.here).down h21).down h27).call h28).is (Built.b1.localize h27.plus)).and (h36.every h66)
    exact Live.close (h1.lam (h3.lam (h8.lam (h15.lam (h21.lam ((h27.any h68).decideProp))))))
  decide

theorem Built.sim_Relabel_Made : Built (@TreeColors.Relabel.Made) (10000000000000) := by
  apply Built.grow
  · let h2 := Area.prop.localize (fun _ : Unit => digit 0)
    let h3 := (Area.sim_Relabel_Sheet.localize (fun _ : Unit => digit 0)).arr h2
    let h5 := Area.nat.localize h3.plus
    let h12 := Area.prop.localize h5.plus
    let h13 := ((((h5.here).bounded).arr (Area.nat.localize h5.plus)).arr (Area.bool.localize h5.plus)).arr h12
    let h14 := h5.pi h13
    let h16 := h14.arr (Area.prop.localize h3.plus)
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.here
    let h24 := ((h19.bounded).arr (Area.nat.localize h18.plus)).arr (Area.bool.localize h18.plus)
    let h26 := Area.nat.localize h24.plus
    let h33 := Area.prop.localize h26.plus
    let h34 := ((((h26.here).bounded).arr (Area.nat.localize h26.plus)).arr (Area.bool.localize h26.plus)).arr h33
    let h35 := h26.pi h34
    let h36 := h35.here
    let h45 := (h36.call ((h19.down h24).down h35)).call ((h24.here).down h35)
    let h49 := h18.lam (h24.lam (h35.every ((((((h16.here).down h18).down h24).down h35).call h36).imp h45)))
    let h52 := Area.nat.localize h14.plus
    let h53 := h52.here
    let h54 := (h14.here).down h52
    let h57 := Area.nat.localize h52.plus
    let h58 := (h53.bounded).arr h57
    let h59 := h58.here
    let h65 := h58.arr (Area.bool.localize h52.plus)
    let h66 := h65.here
    let h71 := h53.down h65
    let h73 := ((Built.sheet_mk.localize h65.plus).call h71).call h66
    let h75 := h54.down h65
    let h79 := h65.every ((((((h3.here).down h14).down h52).down h65).call h73).imp ((h75.call h71).call h66))
    let h83 := (h71.bounded).arr (Area.nat.localize h65.plus)
    let h85 := h83.arr (Area.bool.localize h65.plus)
    let h86 := h85.here
    let h88 := h71.down h85
    let h89 := (h75.down h85).call h88
    let h90 := h66.down h85
    let h98 := (h89.call h86).imp (h89.call ((((Built.sim_Ideals_add.localize h85.plus).call h88).call h90).call h86))
    let h105 := h71.down h83
    let h106 := (h75.down h83).call h105
    let h107 := h66.down h83
    let h113 := h106.call ((((Built.sim_Ideals_shift.localize h83.plus).call h105).call (h83.here)).call h107)
    let h119 := h53.down h57
    let h124 := ((h119.bounded).arr (Area.nat.localize h57.plus)).arr (Area.bool.localize h57.plus)
    let h126 := h119.down h124
    let h128 := (h57.here).down h124
    let h130 := (h126.bounded).arr (h128.bounded)
    let h131 := h130.here
    let h133 := h126.down h130
    let h135 := h128.down h130
    let h140 := ((h54.down h57).down h124).down h130
    let h142 := (h124.here).down h130
    let h149 := ((((Built.sim_Relabel_relocation.localize h130.plus).call h133).call h135).call h131).call h142
    let h151 := ((h140.call h133).call h142).imp ((h140.call h135).call h149)
    let h152 := ((((Built.sim_Relabel_Injects.localize h130.plus).call h133).call h135).call h131).imp h151
    let h156 := h52.every (h57.every (h124.every (h130.every h152)))
    let h157 := (h52.every (h65.every (h83.every ((h106.call h107).imp h113)))).and h156
    let h159 := (h52.every h79).and ((h52.every (h65.every (h85.every ((h89.call h90).imp h98)))).and h157)
    let h161 := h14.lam ((h52.every ((h54.call h53).call (h58.lam (Built.b0.localize h58.plus)))).and h159)
    refine Live.close (Live.congr (h3.lam ((h16.lam h49).call h161)) ?_)
    intro _
    funext b0 b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Relabel.Made b0) ⟨(@TreeColors.Relabel.Made.nil b0), (@TreeColors.Relabel.Made.gen
        b0), (@TreeColors.Relabel.Made.add b0), (@TreeColors.Relabel.Made.mul b0), (fun _ _ _ _ h t => by rw [TreeColors.Relabel.relocate h];exact TreeColors.Relabel.Made.move h t)⟩
    intro m r
    rintro ⟨h0,h1,h2,h3,h4⟩
    induction m with
    | @nil x0 => exact h0 x0
    | @gen x0 x1 x2 => exact h1 x0 x1 x2
    | @add x0 x1 x2 _x3 _x4 ih0 ih1 => exact h2 x0 x1 x2 ih0 ih1
    | @mul x0 x1 x2 _x3 ih0 => exact h3 x0 x1 x2 ih0
    | @move x0 x1 x2 x3 x4 _x5 ih0 => rw [← TreeColors.Relabel.relocate x4];exact h4 x0 x1 x2 x3 x4 ih0
  decide

theorem Built.sim_Relabel_Old : Built (@TreeColors.Relabel.Old) (100000000000000) := by
  apply Built.grow
  · let h2 := Area.sim_Relabel_Sheet.localize (fun _ : Unit => digit 0)
    let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h2
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.sim_Relabel_Sheet.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h21 := (((((h3.here).down h5).down h7).down h9).call h10).is ((h7.here).down h9)
    let h24 := h7.lam (h9.any ((((Built.less.localize h9.plus).call h10).call (((h5.here).down h7).down h9)).and h21))
    exact Live.close (h3.lam (h5.lam h24))
  decide

theorem Built.sim_Relabel_Bounds : Built (@TreeColors.Relabel.Bounds) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Relabel_Sheet.localize h1.plus
    let h4 := h3.here
    let h7 := (Built.sheet_fst.localize h3.plus).call h4
    let h10 := (h1.here).down h3
    let h13 := ((Built.power.localize h3.plus).call h10).call (Live.nat 3 h3.plus)
    let h19 := (Built.sheet_snd.localize h3.plus).call h4
    let h20 := (((Built.sim_Ideals_Small.localize h3.plus).call h7).call h10).call h19
    exact Live.close (h1.lam (h3.lam ((((Built.upto.localize h3.plus).call h7).call h13).and h20)))
  decide

theorem Built.sim_Relabel_Play : Built (@TreeColors.Relabel.Play) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h7 := (Area.nat.localize h3.plus).arr (Area.sim_Relabel_Sheet.localize h3.plus)
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h22 := ((Built.add.localize h9.plus).call ((((h1.here).down h3).down h7).down h9)).call h10
    let h24 := (h7.here).down h9
    let h25 := h24.call h10
    let h30 := ((Built.sim_Relabel_Old.localize h9.plus).call h24).call h10
    let h34 := ((Built.sim_Relabel_Made.localize h9.plus).call h30).call ((Built.sheet_fst.localize h9.plus).call h25)
    let h38 := (h34.call ((Built.sheet_snd.localize h9.plus).call h25)).neg
    let h39 := (((Built.sim_Relabel_Bounds.localize h9.plus).call h22).call h25).and h38
    let h41 := h9.every ((((Built.less.localize h9.plus).call h10).call (((h3.here).down h7).down h9)).imp h39)
    exact Live.close (h1.lam (h3.lam (h7.lam h41)))
  decide

theorem Built.sim_Relabel_run : Built (@TreeColors.Relabel.run) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h8 := (Area.nat.localize h4.plus).arr (Area.sim_Relabel_Sheet.localize h4.plus)
    let h15 := ((Built.sim_Relabel_Play.localize h8.plus).call (((h1.here).down h4).down h8)).call ((h4.here).down h8)
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam (h8.any (h15.call (h8.here))))))
  decide

theorem Built.sim_fortySecondEntry : Built (@TreeColors.fortySecondEntry) (1000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fortyFirstEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Relabel_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory42 : 2^TreeColors.fortySecondEntry < capacitor :=
  affordable Built.sim_fortySecondEntry (q:=228) (by decide) (by decide)

end
end Kinetic
