import KineticTableLaws

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_Table_Holds {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Table.Holds (A i)) (1000000000*u0 + 1000000000) := by
  apply Live.bump
  · let h1 := Zone.sim_Table_Base zA
    let h3 := zA.down h1
    let h8 := h3.arr (h3.arr (h3.arr (h3.arr (Area.prop.localize h1.plus))))
    let h11 := h3.down h8
    let h12 := Area.prop.localize h8.plus
    let h17 := (Area.sim_Machine_Expr.localize h8.plus).arr (h11.arr (h11.arr (h11.arr (h11.arr h12))))
    let h18 := h17.arr h12
    let h20 := Area.sim_Machine_Expr.localize h18.plus
    let h23 := (h11.down h18).down h20
    let h25 := h23.down h23
    let h27 := h25.down h25
    let h29 := h27.down h27
    let h32 := h29.down h29
    let h37 := h32.arr (h32.arr (h32.arr (h32.arr (Area.prop.localize h29.plus))))
    let h38 := (Area.sim_Machine_Expr.localize h29.plus).arr h37
    let h39 := h38.here
    let h56 := ((((h23.here).down h25).down h27).down h29).down h38
    let h60 := (((h25.here).down h27).down h29).down h38
    let h61 := ((h39.call ((((((h20.here).down h23).down h25).down h27).down h29).down h38)).call h56).call h60
    let h66 := (h61.call (((h27.here).down h29).down h38)).call ((h29.here).down h38)
    let h67 := ((((((((h18.here).down h20).down h23).down h25).down h27).down h29).down h38).call h39).imp h66
    let h75 := h17.here
    let h76 := h11.down h17
    let h78 := h76.down h76
    let h80 := h78.down h78
    let h81 := h80.here
    let h84 := ((h75.down h76).down h78).down h80
    let h88 := ((h76.here).down h78).down h80
    let h90 := (h78.here).down h80
    let h96 := ((h1.here).down h8).down h17
    let h100 := (Live.sim_Table_Base_z (h80.down h80)).call (((h96.down h76).down h78).down h80)
    let h101 := ((((h84.call (Built.sim_Machine_Expr_zero.localize h80.plus)).call h88).call h90).call h81).call h100
    let h110 := ((((h84.call (Built.sim_Machine_Expr_x.localize h80.plus)).call h88).call h90).call h81).call h88
    let h119 := ((((h84.call (Built.sim_Machine_Expr_y.localize h80.plus)).call h88).call h90).call h81).call h90
    let h128 := ((((h84.call (Built.sim_Machine_Expr_z.localize h80.plus)).call h88).call h90).call h81).call h81
    let h132 := Area.sim_Machine_Expr.localize h17.plus
    let h133 := h132.here
    let h134 := h76.down h132
    let h136 := h134.down h134
    let h138 := h136.down h136
    let h140 := h138.down h138
    let h142 := h140.down h140
    let h143 := h142.here
    let h144 := h75.down h132
    let h149 := ((((h144.down h134).down h136).down h138).down h140).down h142
    let h154 := ((((h133.down h134).down h136).down h138).down h140).down h142
    let h159 := ((((h134.here).down h136).down h138).down h140).down h142
    let h163 := (((h136.here).down h138).down h140).down h142
    let h166 := ((h138.here).down h140).down h142
    let h168 := (h140.here).down h142
    let h169 := ((((h149.call h154).call h159).call h163).call h166).call h168
    let h170 := h142.down h142
    let h172 := h96.down h132
    let h177 := ((((h172.down h134).down h136).down h138).down h140).down h142
    let h178 := (Live.sim_Table_Base_S h170).call h177
    let h185 := ((h149.call ((Built.sim_Machine_Expr_inc.localize h142.plus).call h154)).call h159).call h163
    let h191 := h140.every (h142.every (h169.imp (((h178.call h168).call h143).imp ((h185.call h166).call h143))))
    let h197 := (Live.sim_Table_Base_z h170).call h177
    let h208 := ((h149.call ((Built.sim_Machine_Expr_dec.localize h142.plus).call h154)).call h159).call h163
    let h211 := (((h168.is h197).and (h143.is h197)).or ((h178.call h143).call h168)).imp ((h208.call h166).call h143)
    let h219 := Area.sim_Machine_Expr.localize h132.plus
    let h220 := h219.here
    let h221 := h134.down h219
    let h223 := h221.down h221
    let h225 := h223.down h223
    let h227 := h225.down h225
    let h229 := h227.down h227
    let h231 := h229.down h229
    let h232 := h231.here
    let h233 := h144.down h219
    let h239 := (((((h233.down h221).down h223).down h225).down h227).down h229).down h231
    let h240 := h133.down h219
    let h246 := (((((h240.down h221).down h223).down h225).down h227).down h229).down h231
    let h252 := (((((h221.here).down h223).down h225).down h227).down h229).down h231
    let h257 := ((((h223.here).down h225).down h227).down h229).down h231
    let h261 := (((h225.here).down h227).down h229).down h231
    let h264 := ((h227.here).down h229).down h231
    let h271 := (((((h220.down h221).down h223).down h225).down h227).down h229).down h231
    let h276 := (h229.here).down h231
    let h280 := h172.down h219
    let h286 := (((((h280.down h221).down h223).down h225).down h227).down h229).down h231
    let h295 := (h239.call (((Built.sim_Machine_Expr_mul.localize h231.plus).call h246).call h271)).call h252
    let h298 := ((h295.call h257).call h261).call h232
    let h299 := (((((Live.sim_Table_Base_mul (h231.down h231)).call h286).call h264).call h276).call h232).imp h298
    let h300 := (((((h239.call h271).call h252).call h257).call h261).call h276).imp h299
    let h303 := h229.every (h231.every ((((((h239.call h246).call h252).call h257).call h261).call h264).imp h300))
    let h310 := Area.sim_Machine_Expr.localize h219.plus
    let h312 := h221.down h310
    let h314 := h312.down h312
    let h316 := h314.down h314
    let h318 := h316.down h316
    let h319 := h318.here
    let h324 := ((((h233.down h310).down h312).down h314).down h316).down h318
    let h329 := ((((h240.down h310).down h312).down h314).down h316).down h318
    let h333 := (((h312.here).down h314).down h316).down h318
    let h336 := ((h314.here).down h316).down h318
    let h338 := (h316.here).down h318
    let h340 := h318.down h318
    let h346 := ((((h280.down h310).down h312).down h314).down h316).down h318
    let h348 := ((((h324.call h329).call h333).call h336).call h338).call ((Live.sim_Table_Base_z h340).call h346)
    let h353 := ((((h220.down h310).down h312).down h314).down h316).down h318
    let h365 := ((((h310.here).down h312).down h314).down h316).down h318
    let h367 := h324.call ((((Built.sim_Machine_Expr_test.localize h318.plus).call h329).call h353).call h365)
    let h371 := (((h367.call h333).call h336).call h338).call h319
    let h374 := h318.every (h348.imp ((((((h324.call h353).call h333).call h336).call h338).call h319).imp h371))
    let h381 := h340.here
    let h382 := h324.down h340
    let h383 := h329.down h340
    let h385 := h333.down h340
    let h387 := h336.down h340
    let h389 := h338.down h340
    let h391 := h319.down h340
    let h393 := h340.down h340
    let h399 := h365.down h340
    let h407 := h353.down h340
    let h410 := h382.call ((((Built.sim_Machine_Expr_test.localize h340.plus).call h383).call h407).call h399)
    let h414 := (((h410.call h385).call h387).call h389).call h381
    let h415 := (((((h382.call h399).call h385).call h387).call h389).call h381).imp h414
    let h416 := ((h391.is ((Live.sim_Table_Base_z h393).call (h346.down h340))).neg).imp h415
    let h419 := h318.every (h340.every ((((((h382.call h383).call h385).call h387).call h389).call h391).imp h416))
    let h427 := h393.down h393
    let h428 := h427.here
    let h430 := (h382.down h393).down h427
    let h432 := (h383.down h393).down h427
    let h435 := (h385.down h393).down h427
    let h438 := (h387.down h393).down h427
    let h441 := (h389.down h393).down h427
    let h444 := (h391.down h393).down h427
    let h447 := (h407.down h393).down h427
    let h453 := (h381.down h393).down h427
    let h456 := (h399.down h393).down h427
    let h461 := (h393.here).down h427
    let h470 := ((((((((h8.here).down h17).down h132).down h219).down h310).down h312).down h314).down h316).down h318
    let h482 := h430.call ((((Built.sim_Machine_Expr_call.localize h427.plus).call h432).call h447).call h456)
    let h486 := (((h482.call h435).call h438).call h441).call h428
    let h487 := (((((((h470.down h340).down h393).down h427).call h444).call h453).call h461).call h428).imp h486
    let h488 := (((((h430.call h456).call h435).call h438).call h441).call h461).imp h487
    let h489 := (((((h430.call h447).call h435).call h438).call h441).call h453).imp h488
    let h492 := h393.every (h427.every ((((((h430.call h432).call h435).call h438).call h441).call h444).imp h489))
    let h499 := h219.every (h310.every (h312.every (h314.every (h316.every (h318.every (h340.every h492))))))
    let h500 := h132.every h499
    let h501 := (h132.every (h219.every (h310.every (h312.every (h314.every (h316.every h419)))))).and h500
    let h502 := (h132.every (h219.every (h310.every (h312.every (h314.every (h316.every h374)))))).and h501
    let h503 := (h132.every (h219.every (h221.every (h223.every (h225.every (h227.every h303)))))).and h502
    let h504 := (h132.every (h134.every (h136.every (h138.every (h140.every (h142.every (h169.imp h211))))))).and h503
    let h505 := (h132.every (h134.every (h136.every (h138.every h191)))).and h504
    let h507 := (h76.every (h78.every (h80.every h119))).and ((h76.every (h78.every (h80.every h128))).and h505)
    let h509 := (h76.every (h78.every (h80.every h101))).and ((h76.every (h78.every (h80.every h110))).and h507)
    let h511 := (h18.lam (h20.lam (h23.lam (h25.lam (h27.lam (h29.lam (h38.every h67))))))).call (h17.lam h509)
    refine Live.congr (h1.lam (h8.lam h511)) ?_
    intro i
    funext b1 b2 b3 b4 b5 b6 b7
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Table.Holds (A i) b1 b2) ⟨(@TreeColors.Table.Holds.lit (A i) b1 b2),
        (@TreeColors.Table.Holds.vx (A i) b1 b2), (@TreeColors.Table.Holds.vy (A i) b1 b2),
        (@TreeColors.Table.Holds.vz (A i) b1 b2), (@TreeColors.Table.Holds.up (A i) b1 b2),
        (@TreeColors.Table.Holds.down (A i) b1 b2), (@TreeColors.Table.Holds.times (A i) b1 b2),
        (@TreeColors.Table.Holds.yes (A i) b1 b2), (@TreeColors.Table.Holds.no (A i) b1 b2),
        (@TreeColors.Table.Holds.call (A i) b1 b2)⟩
    intro m r
    rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    induction m with
    | @lit x0 x1 x2 => exact h0 x0 x1 x2
    | @vx x0 x1 x2 => exact h1 x0 x1 x2
    | @vy x0 x1 x2 => exact h2 x0 x1 x2
    | @vz x0 x1 x2 => exact h3 x0 x1 x2
    | @up x0 x1 x2 x3 x4 x5 _x6 x7 ih0 => exact h4 x0 x1 x2 x3 x4 x5 ih0 x7
    | @down x0 x1 x2 x3 x4 x5 _x6 x7 ih0 => exact h5 x0 x1 x2 x3 x4 x5 ih0 x7
    | @times x0 x1 x2 x3 x4 x5 x6 x7 _x8 _x9 x10 ih0 ih1 => exact h6 x0 x1 x2 x3 x4 x5 x6 x7 ih0 ih1 x10
    | @yes x0 x1 x2 x3 x4 x5 x6 _x7 _x8 ih0 ih1 => exact h7 x0 x1 x2 x3 x4 x5 x6 ih0 ih1
    | @no x0 x1 x2 x3 x4 x5 x6 x7 _x8 x9 _x10 ih0 ih1 => exact h8 x0 x1 x2 x3 x4 x5 x6 x7 ih0 x9 ih1
    | @call x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 _x10 _x11 _x12 x13 ih0 ih1 ih2 => exact h9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 ih0 ih1 ih2 x13
  omega

theorem Live.sim_Table_Fixed {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Table.Fixed (A i)) (100000000000*u0 + 100000000000) := by
  apply Live.bump
  · let h1 := Zone.sim_Table_Base zA
    let h3 := Area.sim_Machine_Expr.localize h1.plus
    let h6 := (zA.down h1).down h3
    let h11 := h6.arr (h6.arr (h6.arr (h6.arr (Area.prop.localize h3.plus))))
    let h13 := h6.down h11
    let h15 := h13.down h13
    let h17 := h15.down h15
    let h19 := h17.down h17
    let h20 := h19.here
    let h24 := ((((h11.here).down h13).down h15).down h17).down h19
    let h27 := (((h13.here).down h15).down h17).down h19
    let h30 := ((h15.here).down h17).down h19
    let h32 := (h17.here).down h19
    let h42 := ((((((h1.here).down h3).down h11).down h13).down h15).down h17).down h19
    let h49 := (((((h3.here).down h11).down h13).down h15).down h17).down h19
    let h53 := ((((((Live.sim_Table_Holds (h19.down h19)).call h42).call h24).call h49).call h27).call h30).call h32
    let h58 := h15.every (h17.every (h19.every (((((h24.call h27).call h30).call h32).call h20).iff (h53.call h20))))
    exact (h1.lam (h3.lam (h11.lam (h13.every h58))))
  omega

theorem Built.sim_Table_Model : Built (@TreeColors.Table.Model) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Machine_Expr.localize h1.plus
    let h5 := Area.sim_Machine_Expr.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h10 := Zone.sim_Table_Base (h8.bounded)
    let h12 := h8.down h10
    let h13 := h12.bounded
    let h18 := h13.arr (h13.arr (h13.arr (h13.arr (Area.prop.localize h10.plus))))
    let h19 := h18.here
    let h20 := h12.down h18
    let h21 := h20.bounded
    let h23 := (h10.here).down h18
    let h31 := ((Live.sim_Table_Fixed h21).call h23).call (((((h3.here).down h5).down h7).down h10).down h18)
    let h34 := h20.down h21
    let h35 := h34.bounded
    let h38 := (h34.down h35).bounded
    let h41 := (h23.down h21).down h35
    let h49 := (((((((h1.here).down h3).down h5).down h7).down h10).down h18).down h21).down h35
    let h51 := (h21.here).down h35
    let h62 := (((((h5.here).down h7).down h10).down h18).down h21).down h35
    let h66 := (Live.sim_Table_Base_z h38).call h41
    let h67 := (((((Live.sim_Table_Holds h38).call h41).call ((h19.down h21).down h35)).call h62).call h51).call h66
    let h70 := ((((Live.sim_Table_Num h38).call h41).call h49).call h51).and ((h67.call h66).call (h35.here))
    let h75 := h18.any (((Live.sim_Table_Laws h21).call h23).and ((h31.call h19).and (h21.any (h35.any h70))))
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam (h10.any h75)))))
  decide

theorem Built.sim_Table_Score : Built (@TreeColors.Table.Score) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Machine_Expr.localize h1.plus
    let h5 := Area.sim_Machine_Expr.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h11 := Built.sim_Machine_cost.localize h7.plus
    let h13 := ((h3.here).down h5).down h7
    let h16 := (h5.here).down h7
    let h18 := ((Built.add.localize h7.plus).call (h11.call h13)).call (h11.call h16)
    let h22 := (((h1.here).down h3).down h5).down h7
    let h29 := Area.nat.localize h7.plus
    let h30 := h29.here
    let h36 := h16.down h29
    let h37 := (((Built.sim_Table_Model.localize h29.plus).call (h22.down h29)).call (h13.down h29)).call h36
    let h44 := h29.every ((h37.call h30).imp (((Built.upto.localize h29.plus).call (h8.down h29)).call h30))
    let h45 := (((((Built.sim_Table_Model.localize h7.plus).call h22).call h13).call h16).call h8).and h44
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam ((((Built.upto.localize h7.plus).call h18).call h22).and h45)))))
  decide

theorem Built.sim_Table_best : Built (@TreeColors.Table.best) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.sim_Machine_Expr.localize h4.plus
    let h8 := Area.sim_Machine_Expr.localize h6.plus
    let h15 := (h6.here).down h8
    let h16 := ((Built.sim_Table_Score.localize h8.plus).call ((((h1.here).down h4).down h6).down h8)).call h15
    let h23 := h4.lam (h6.any (h8.any ((h16.call (h8.here)).call (((h4.here).down h6).down h8))))
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call h23))
  decide

theorem Built.sim_twelfthEntry : Built (@TreeColors.twelfthEntry) (10000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eleventhEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Table_best.localize (fun _ : Unit => digit 0)).call h2)
  decide

end
end Kinetic
