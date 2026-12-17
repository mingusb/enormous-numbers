import KineticExpressions

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Machine_cost : Built (@TreeColors.Machine.cost) (1000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (Area.sim_Machine_Expr.localize (fun _ : Unit => digit 0)).arr h2
    let h4 := h3.here
    let h7 := Live.nat 1 h3.plus
    let h18 := Area.sim_Machine_Expr.localize h3.plus
    let h19 := h18.here
    let h20 := h4.down h18
    let h28 := ((Built.add.localize h18.plus).call (h20.call h19)).call (Live.nat 1 h18.plus)
    let h36 := Area.sim_Machine_Expr.localize h18.plus
    let h37 := h36.here
    let h38 := h20.down h36
    let h40 := h19.down h36
    let h44 := Built.add.localize h36.plus
    let h51 := (h44.call ((h44.call (h38.call h40)).call (h38.call h37))).call (Live.nat 1 h36.plus)
    let h53 := h36.every ((h38.call (((Built.sim_Machine_Expr_mul.localize h36.plus).call h40).call h37)).is h51)
    let h55 := Area.sim_Machine_Expr.localize h36.plus
    let h56 := h55.here
    let h57 := h38.down h55
    let h59 := h40.down h55
    let h61 := h37.down h55
    let h65 := Built.add.localize h55.plus
    let h74 := Live.nat 1 h55.plus
    let h75 := (h65.call ((h65.call ((h65.call (h57.call h59)).call (h57.call h61))).call (h57.call h56))).call h74
    let h76 := (h57.call ((((Built.sim_Machine_Expr_test.localize h55.plus).call h59).call h61).call h56)).is h75
    let h85 := (h57.call ((((Built.sim_Machine_Expr_call.localize h55.plus).call h59).call h61).call h56)).is h75
    let h89 := (h18.every (h36.every (h55.every h76))).and (h18.every (h36.every (h55.every h85)))
    let h90 := (h18.every h53).and h89
    let h91 := (h18.every ((h20.call ((Built.sim_Machine_Expr_dec.localize h18.plus).call h19)).is h28)).and h90
    let h92 := (h18.every ((h20.call ((Built.sim_Machine_Expr_inc.localize h18.plus).call h19)).is h28)).and h91
    let h93 := ((h4.call (Built.sim_Machine_Expr_z.localize h3.plus)).is h7).and h92
    let h94 := ((h4.call (Built.sim_Machine_Expr_y.localize h3.plus)).is h7).and h93
    let h95 := ((h4.call (Built.sim_Machine_Expr_x.localize h3.plus)).is h7).and h94
    refine Live.close (Live.solve (h3.lam (((h4.call (Built.sim_Machine_Expr_zero.localize h3.plus)).is h7).and h95)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩
      funext val
      induction val with
      | zero => rw [TreeColors.Machine.cost.eq_1, z0]
      | x => rw [TreeColors.Machine.cost.eq_2, z1]
      | y => rw [TreeColors.Machine.cost.eq_3, z2]
      | z => rw [TreeColors.Machine.cost.eq_4, z3]
      | inc b0 i0 => rw [TreeColors.Machine.cost.eq_5, z4, i0]
      | dec b0 i0 => rw [TreeColors.Machine.cost.eq_6, z5, i0]
      | mul b0 b1 i0 i1 => rw [TreeColors.Machine.cost.eq_7, z6, i0, i1]; rfl
      | test b0 b1 b2 i0 i1 i2 => rw [TreeColors.Machine.cost.eq_8, z7, i0, i1, i2]; rfl
      | call b0 b1 b2 i0 i1 i2 => rw [TreeColors.Machine.cost.eq_9, z8, i0, i1, i2]; rfl
    rintro rfl
    exact ⟨@TreeColors.Machine.cost.eq_1,@TreeColors.Machine.cost.eq_2,@TreeColors.Machine.cost.eq_3,@TreeColors.Machine.cost.eq_4,@TreeColors.Machine.cost.eq_5,@TreeColors.Machine.cost.eq_6,@TreeColors.Machine.cost.eq_7,@TreeColors.Machine.cost.eq_8,@TreeColors.Machine.cost.eq_9⟩
  decide

theorem Built.sim_Machine_Eval : Built (@TreeColors.Machine.Eval) (10000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Machine_Expr.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Machine_Expr.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h14 := Area.nat.localize h11.plus
    let h19 := h14.arr (h14.arr (h14.arr (h14.arr (Area.prop.localize h11.plus))))
    let h20 := (Area.sim_Machine_Expr.localize h11.plus).arr h19
    let h21 := h20.here
    let h22 := Area.nat.localize h20.plus
    let h24 := Area.nat.localize h22.plus
    let h26 := Area.nat.localize h24.plus
    let h27 := h26.here
    let h30 := ((h21.down h22).down h24).down h26
    let h34 := ((h22.here).down h24).down h26
    let h36 := (h24.here).down h26
    let h39 := Live.nat 0 h26.plus
    let h40 := ((((h30.call (Built.sim_Machine_Expr_zero.localize h26.plus)).call h34).call h36).call h27).call h39
    let h49 := ((((h30.call (Built.sim_Machine_Expr_x.localize h26.plus)).call h34).call h36).call h27).call h34
    let h58 := ((((h30.call (Built.sim_Machine_Expr_y.localize h26.plus)).call h34).call h36).call h27).call h36
    let h67 := ((((h30.call (Built.sim_Machine_Expr_z.localize h26.plus)).call h34).call h36).call h27).call h27
    let h71 := Area.sim_Machine_Expr.localize h20.plus
    let h72 := h71.here
    let h73 := Area.nat.localize h71.plus
    let h75 := Area.nat.localize h73.plus
    let h77 := Area.nat.localize h75.plus
    let h79 := Area.nat.localize h77.plus
    let h80 := h79.here
    let h81 := h21.down h71
    let h85 := (((h81.down h73).down h75).down h77).down h79
    let h89 := (((h72.down h73).down h75).down h77).down h79
    let h93 := (((h73.here).down h75).down h77).down h79
    let h96 := ((h75.here).down h77).down h79
    let h98 := (h77.here).down h79
    let h100 := ((((h85.call h89).call h93).call h96).call h98).call h80
    let h106 := (((h85.call ((Built.sim_Machine_Expr_inc.localize h79.plus).call h89)).call h93).call h96).call h98
    let h109 := Live.nat 1 h79.plus
    let h114 := h77.every (h79.every (h100.imp (h106.call (((Built.add.localize h79.plus).call h80).call h109))))
    let h123 := (((h85.call ((Built.sim_Machine_Expr_dec.localize h79.plus).call h89)).call h93).call h96).call h98
    let h130 := h77.every (h79.every (h100.imp (h123.call (((Built.sub.localize h79.plus).call h80).call h109))))
    let h134 := Area.sim_Machine_Expr.localize h71.plus
    let h135 := h134.here
    let h136 := Area.nat.localize h134.plus
    let h138 := Area.nat.localize h136.plus
    let h140 := Area.nat.localize h138.plus
    let h142 := Area.nat.localize h140.plus
    let h144 := Area.nat.localize h142.plus
    let h145 := h144.here
    let h146 := h81.down h134
    let h151 := ((((h146.down h136).down h138).down h140).down h142).down h144
    let h152 := h72.down h134
    let h157 := ((((h152.down h136).down h138).down h140).down h142).down h144
    let h162 := ((((h136.here).down h138).down h140).down h142).down h144
    let h166 := (((h138.here).down h140).down h142).down h144
    let h169 := ((h140.here).down h142).down h144
    let h171 := (h142.here).down h144
    let h177 := ((((h135.down h136).down h138).down h140).down h142).down h144
    let h187 := (h151.call (((Built.sim_Machine_Expr_mul.localize h144.plus).call h157).call h177)).call h162
    let h193 := ((h187.call h166).call h169).call (((Built.mul.localize h144.plus).call h171).call h145)
    let h194 := (((((h151.call h177).call h162).call h166).call h169).call h145).imp h193
    let h197 := h142.every (h144.every ((((((h151.call h157).call h162).call h166).call h169).call h171).imp h194))
    let h203 := Area.sim_Machine_Expr.localize h134.plus
    let h205 := Area.nat.localize h203.plus
    let h207 := Area.nat.localize h205.plus
    let h209 := Area.nat.localize h207.plus
    let h211 := Area.nat.localize h209.plus
    let h212 := h211.here
    let h217 := ((((h146.down h203).down h205).down h207).down h209).down h211
    let h222 := ((((h152.down h203).down h205).down h207).down h209).down h211
    let h226 := (((h205.here).down h207).down h209).down h211
    let h229 := ((h207.here).down h209).down h211
    let h231 := (h209.here).down h211
    let h239 := ((((h135.down h203).down h205).down h207).down h209).down h211
    let h251 := ((((h203.here).down h205).down h207).down h209).down h211
    let h253 := h217.call ((((Built.sim_Machine_Expr_test.localize h211.plus).call h222).call h239).call h251)
    let h257 := (((h253.call h226).call h229).call h231).call h212
    let h258 := (((((h217.call h239).call h226).call h229).call h231).call h212).imp h257
    let h259 := (((((h217.call h222).call h226).call h229).call h231).call (Live.nat 0 h211.plus)).imp h258
    let h266 := h71.every (h134.every (h203.every (h205.every (h207.every (h209.every (h211.every h259))))))
    let h267 := Area.nat.localize h211.plus
    let h268 := h267.here
    let h269 := h217.down h267
    let h270 := h222.down h267
    let h272 := h226.down h267
    let h274 := h229.down h267
    let h276 := h231.down h267
    let h281 := ((Built.add.localize h267.plus).call h268).call (Live.nat 1 h267.plus)
    let h283 := h251.down h267
    let h288 := h212.down h267
    let h292 := h239.down h267
    let h295 := h269.call ((((Built.sim_Machine_Expr_test.localize h267.plus).call h270).call h292).call h283)
    let h299 := (((h295.call h272).call h274).call h276).call h288
    let h300 := (((((h269.call h283).call h272).call h274).call h276).call h288).imp h299
    let h303 := h211.every (h267.every ((((((h269.call h270).call h272).call h274).call h276).call h281).imp h300))
    let h310 := Area.nat.localize h267.plus
    let h312 := Area.nat.localize h310.plus
    let h313 := h312.here
    let h315 := (h269.down h310).down h312
    let h317 := (h270.down h310).down h312
    let h320 := (h272.down h310).down h312
    let h323 := (h274.down h310).down h312
    let h326 := (h276.down h310).down h312
    let h329 := (h288.down h310).down h312
    let h332 := (h292.down h310).down h312
    let h338 := (h268.down h310).down h312
    let h341 := (h283.down h310).down h312
    let h346 := (h310.here).down h312
    let h355 := ((((((((h1.here).down h3).down h5).down h7).down h9).down h11).down h20).down h71).down h134
    let h363 := (((((((h355.down h203).down h205).down h207).down h209).down h211).down h267).down h310).down h312
    let h373 := h315.call ((((Built.sim_Machine_Expr_call.localize h312.plus).call h317).call h332).call h341)
    let h377 := (((h373.call h320).call h323).call h326).call h313
    let h378 := (((((h315.call h363).call h329).call h338).call h346).call h313).imp h377
    let h379 := (((((h315.call h341).call h320).call h323).call h326).call h346).imp h378
    let h380 := (((((h315.call h332).call h320).call h323).call h326).call h338).imp h379
    let h383 := h310.every (h312.every ((((((h315.call h317).call h320).call h323).call h326).call h329).imp h380))
    let h390 := h134.every (h203.every (h205.every (h207.every (h209.every (h211.every (h267.every h383))))))
    let h401 := ((((h5.here).down h7).down h9).down h11).down h20
    let h405 := (((h7.here).down h9).down h11).down h20
    let h406 := ((h21.call ((((((h3.here).down h5).down h7).down h9).down h11).down h20)).call h401).call h405
    let h412 := (h71.every h390).imp ((h406.call (((h9.here).down h11).down h20)).call ((h11.here).down h20))
    let h414 := h266.imp ((h71.every (h134.every (h203.every (h205.every (h207.every (h209.every h303)))))).imp h412)
    let h415 := (h71.every (h134.every (h136.every (h138.every (h140.every h197))))).imp h414
    let h417 := (h71.every (h73.every (h75.every h114))).imp ((h71.every (h73.every (h75.every h130))).imp h415)
    let h419 := (h22.every (h24.every (h26.every h58))).imp ((h22.every (h24.every (h26.every h67))).imp h417)
    let h421 := (h22.every (h24.every (h26.every h40))).imp ((h22.every (h24.every (h26.every h49))).imp h419)
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.lam (h7.lam (h9.lam (h11.lam (h20.every h421))))))) ?_)
    intro _
    funext b0 b1 b2 b3 b4 b5
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Machine.Eval b0) (@TreeColors.Machine.Eval.lit b0) (@TreeColors.Machine.Eval.vx b0)
        (@TreeColors.Machine.Eval.vy b0) (@TreeColors.Machine.Eval.vz b0) (@TreeColors.Machine.Eval.up b0)
        (@TreeColors.Machine.Eval.down b0) (@TreeColors.Machine.Eval.product b0) (@TreeColors.Machine.Eval.yes
        b0) (@TreeColors.Machine.Eval.no b0) (@TreeColors.Machine.Eval.run b0)
    intro m r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    induction m with
    | @lit x0 x1 x2 => exact h0 x0 x1 x2
    | @vx x0 x1 x2 => exact h1 x0 x1 x2
    | @vy x0 x1 x2 => exact h2 x0 x1 x2
    | @vz x0 x1 x2 => exact h3 x0 x1 x2
    | @up x0 x1 x2 x3 x4 _x5 ih0 => exact h4 x0 x1 x2 x3 x4 ih0
    | @down x0 x1 x2 x3 x4 _x5 ih0 => exact h5 x0 x1 x2 x3 x4 ih0
    | @product x0 x1 x2 x3 x4 x5 x6 _x7 _x8 ih0 ih1 => exact h6 x0 x1 x2 x3 x4 x5 x6 ih0 ih1
    | @yes x0 x1 x2 x3 x4 x5 x6 _x7 _x8 ih0 ih1 => exact h7 x0 x1 x2 x3 x4 x5 x6 ih0 ih1
    | @no x0 x1 x2 x3 x4 x5 x6 x7 _x8 _x9 ih0 ih1 => exact h8 x0 x1 x2 x3 x4 x5 x6 x7 ih0 ih1
    | @run x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 _x10 _x11 _x12 _x13 ih0 ih1 ih2 ih3 => exact h9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 ih0 ih1 ih2 ih3
  decide

theorem Built.sim_Machine_Output : Built (@TreeColors.Machine.Output) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.sim_Machine_Expr.localize h3.plus
    let h7 := Area.sim_Machine_Expr.localize h5.plus
    let h8 := h7.here
    let h11 := Built.sim_Machine_cost.localize h7.plus
    let h12 := (h5.here).down h7
    let h16 := ((Built.add.localize h7.plus).call (h11.call h12)).call (h11.call h8)
    let h20 := (((h1.here).down h3).down h5).down h7
    let h26 := Live.nat 0 h7.plus
    let h28 := (((((Built.sim_Machine_Eval.localize h7.plus).call h12).call h8).call h20).call h26).call h26
    let h33 := h7.any ((((Built.le.localize h7.plus).call h16).call h20).and (h28.call (((h3.here).down h5).down h7)))
    exact Live.close (h1.lam (h3.lam (h5.any h33)))
  decide

theorem Built.sim_Machine_best : Built (@TreeColors.Machine.best) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := h1.lam ((Built.peak.localize h1.plus).call ((Built.sim_Machine_Output.localize h1.plus).call (h1.here)))
    exact Live.close h7
  decide

theorem Built.sim_eighthEntry : Built (@TreeColors.eighthEntry) (1000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventhEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Machine_best.localize (fun _ : Unit => digit 0)).call h2)
  decide


theorem programCheck : 2^TreeColors.eighthEntry < capacitor :=
  affordable Built.sim_eighthEntry (q:=88) (by decide) (by decide)

end
end Kinetic
