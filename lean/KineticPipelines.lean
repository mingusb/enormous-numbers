import KineticSpaces

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Pipeline_text : Built (@TreeColors.Pipeline.text) (100000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h4 := (Area.sim_Machine_Expr.localize (fun _ : Unit => digit 0)).arr h3
    let h5 := h4.here
    let h8 := Area.nat.localize h4.plus
    let h9 := Live.cons h8
    let h12 := Live.nil h8
    let h14 := (h5.call (Built.sim_Machine_Expr_zero.localize h4.plus)).is ((h9.call (Live.nat 0 h4.plus)).call h12)
    let h20 := (h5.call (Built.sim_Machine_Expr_x.localize h4.plus)).is ((h9.call (Live.nat 1 h4.plus)).call h12)
    let h26 := (h5.call (Built.sim_Machine_Expr_y.localize h4.plus)).is ((h9.call (Live.nat 2 h4.plus)).call h12)
    let h32 := (h5.call (Built.sim_Machine_Expr_z.localize h4.plus)).is ((h9.call (Live.nat 3 h4.plus)).call h12)
    let h33 := Area.sim_Machine_Expr.localize h4.plus
    let h34 := h33.here
    let h35 := h5.down h33
    let h40 := Live.cons (Area.nat.localize h33.plus)
    let h43 := h35.call h34
    let h44 := (h40.call (Live.nat 4 h33.plus)).call h43
    let h52 := (h40.call (Live.nat 5 h33.plus)).call h43
    let h55 := Area.sim_Machine_Expr.localize h33.plus
    let h56 := h55.here
    let h57 := h35.down h55
    let h59 := h34.down h55
    let h63 := Area.nat.localize h55.plus
    let h71 := ((Live.append h63).call (h57.call h59)).call (h57.call h56)
    let h72 := ((Live.cons h63).call (Live.nat 6 h55.plus)).call h71
    let h74 := h55.every ((h57.call (((Built.sim_Machine_Expr_mul.localize h55.plus).call h59).call h56)).is h72)
    let h76 := Area.sim_Machine_Expr.localize h55.plus
    let h77 := h76.here
    let h78 := h57.down h76
    let h80 := h59.down h76
    let h82 := h56.down h76
    let h86 := Area.nat.localize h76.plus
    let h87 := Live.cons h86
    let h90 := Live.append h86
    let h97 := (h90.call ((h90.call (h78.call h80)).call (h78.call h82))).call (h78.call h77)
    let h98 := (h87.call (Live.nat 7 h76.plus)).call h97
    let h99 := (h78.call ((((Built.sim_Machine_Expr_test.localize h76.plus).call h80).call h82).call h77)).is h98
    let h110 := (h87.call (Live.nat 8 h76.plus)).call h97
    let h111 := (h78.call ((((Built.sim_Machine_Expr_call.localize h76.plus).call h80).call h82).call h77)).is h110
    let h115 := (h33.every (h55.every (h76.every h99))).and (h33.every (h55.every (h76.every h111)))
    let h116 := (h33.every h74).and h115
    let h117 := (h33.every ((h35.call ((Built.sim_Machine_Expr_dec.localize h33.plus).call h34)).is h52)).and h116
    let h118 := (h33.every ((h35.call ((Built.sim_Machine_Expr_inc.localize h33.plus).call h34)).is h44)).and h117
    refine Live.close (Live.solve (h4.lam (h14.and (h20.and (h26.and (h32.and h118))))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩
      funext val
      induction val with
      | zero => rw [TreeColors.Pipeline.text.eq_1, z0]
      | x => rw [TreeColors.Pipeline.text.eq_2, z1]
      | y => rw [TreeColors.Pipeline.text.eq_3, z2]
      | z => rw [TreeColors.Pipeline.text.eq_4, z3]
      | inc b0 i0 => rw [TreeColors.Pipeline.text.eq_5, z4, i0]
      | dec b0 i0 => rw [TreeColors.Pipeline.text.eq_6, z5, i0]
      | mul b0 b1 i0 i1 => rw [TreeColors.Pipeline.text,z6,i0,i1];rfl
      | test b0 b1 b2 i0 i1 i2 => rw [TreeColors.Pipeline.text,z7,i0,i1,i2];rfl
      | call b0 b1 b2 i0 i1 i2 => rw [TreeColors.Pipeline.text,z8,i0,i1,i2];rfl
    rintro rfl
    exact ⟨@TreeColors.Pipeline.text.eq_1,@TreeColors.Pipeline.text.eq_2,@TreeColors.Pipeline.text.eq_3,@TreeColors.Pipeline.text.eq_4,@TreeColors.Pipeline.text.eq_5,@TreeColors.Pipeline.text.eq_6,@TreeColors.Pipeline.text.eq_7,@TreeColors.Pipeline.text.eq_8,@TreeColors.Pipeline.text.eq_9⟩
  decide

theorem Built.sim_Pipeline_body : Built (@TreeColors.Pipeline.body) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Machine_Expr.localize (fun _ : Unit => digit 0)
    let h6 := ((h1.prod h1).list).arr ((Area.nat.localize (fun _ : Unit => digit 0)).list)
    let h7 := h6.here
    let h8 := Area.sim_Machine_Expr.localize h6.plus
    let h16 := Area.sim_Machine_Expr.localize h8.plus
    let h18 := Area.sim_Machine_Expr.localize h16.plus
    let h20 := (h18.prod h18).list
    let h21 := h20.here
    let h24 := ((h7.down h8).down h16).down h20
    let h25 := Area.sim_Machine_Expr.localize h20.plus
    let h30 := ((h8.here).down h16).down h20
    let h32 := (h16.here).down h20
    let h36 := h24.call (((Live.cons (h25.prod h25)).call (((Live.paired h25 h25).call h30).call h32)).call h21)
    let h37 := Area.nat.localize h20.plus
    let h41 := Live.append h37
    let h42 := Built.sim_Pipeline_text.localize h20.plus
    let h49 := (h41.call ((h41.call (h42.call h30)).call (h42.call h32))).call (h24.call h21)
    let h54 := h8.every (h16.every (h20.every (h36.is (((Live.cons h37).call (Live.nat 9 h20.plus)).call h49))))
    refine Live.close (Live.solve (h6.lam (((h7.call (Live.nil (h8.prod h8))).is (Live.nil (Area.nat.localize h6.plus))).and h54)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext s
      induction s with
      | nil => exact u.symm
      | cons x l ih => rcases x with ⟨p,e⟩;rw [TreeColors.Pipeline.body,v,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Pipeline.body.eq_1,@TreeColors.Pipeline.body.eq_2⟩
  decide

theorem Built.sim_Pipeline_packet : Built (@TreeColors.Pipeline.packet) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Machine_Expr.localize (fun _ : Unit => digit 0)
    let h3 := (h1.prod h1).list
    let h5 := Area.nat.localize h3.plus
    let h14 := ((Live.cons h5).call (Live.nat 10 h3.plus)).call (Live.nil h5)
    exact Live.close (h3.lam (((Live.append h5).call ((Built.sim_Pipeline_body.localize h3.plus).call (h3.here))).call h14))
  decide

theorem Built.sim_Pipeline_Result : Built (@TreeColors.Pipeline.Result) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Machine_Expr.localize (fun _ : Unit => digit 0)
    let h3 := (h1.prod h1).list
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.sim_Machine_Expr.localize h7.plus
    let h12 := Area.nat.localize h7.plus
    let h16 := ((h9.prod h9).list).arr (h12.arr (h12.arr (Area.prop.localize h7.plus)))
    let h17 := h16.here
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.here
    let h20 := h17.down h18
    let h21 := Area.sim_Machine_Expr.localize h18.plus
    let h29 := Area.sim_Machine_Expr.localize h21.plus
    let h31 := Area.nat.localize h29.plus
    let h33 := Area.sim_Machine_Expr.localize h31.plus
    let h35 := (h33.prod h33).list
    let h37 := Area.nat.localize h35.plus
    let h38 := h37.here
    let h43 := ((((h21.here).down h29).down h31).down h35).down h37
    let h47 := (((h29.here).down h31).down h35).down h37
    let h53 := ((((h19.down h21).down h29).down h31).down h35).down h37
    let h55 := Live.nat 0 h37.plus
    let h57 := (((((Built.sim_Machine_Eval.localize h37.plus).call h43).call h47).call h53).call h55).call h55
    let h59 := ((h31.here).down h35).down h37
    let h65 := ((((h20.down h21).down h29).down h31).down h35).down h37
    let h66 := (h35.here).down h37
    let h70 := Area.sim_Machine_Expr.localize h37.plus
    let h78 := h65.call (((Live.cons (h70.prod h70)).call (((Live.paired h70 h70).call h43).call h47)).call h66)
    let h83 := h37.every ((h57.call h59).imp ((((h65.call h66).call h59).call h38).imp ((h78.call h53).call h38)))
    let h96 := (h7.here).down h16
    let h97 := ((h17.call ((((h3.here).down h5).down h7).down h16)).call (((h5.here).down h7).down h16)).call h96
    let h98 := (h18.every (h21.every (h29.every (h31.every (h35.every h83))))).imp h97
    let h101 := h7.lam (h16.every ((h18.every (((h20.call (Live.nil (h21.prod h21))).call h19).call h19)).imp h98))
    refine Live.close (Live.congr (h3.lam (h5.lam h101)) ?_)
    intro _
    funext b0 b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Pipeline.Result) (@TreeColors.Pipeline.Result.done)
        (@TreeColors.Pipeline.Result.step)
    intro m r h0 h1
    induction m with
    | @done x0 => exact h0 x0
    | @step x0 x1 x2 x3 x4 x5 x6 _x7 ih0 => exact h1 x0 x1 x2 x3 x4 x5 x6 ih0
  decide

theorem Built.sim_Pipeline_Output : Built (@TreeColors.Pipeline.Output) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Machine_Expr.localize h6.plus
    let h10 := (h8.prod h8).list
    let h13 := (Area.nat.localize h10.plus).list
    let h18 := (h10.here).down h13
    let h19 := (Built.sim_Pipeline_packet.localize h13.plus).call h18
    let h24 := (((h4.here).down h6).down h10).down h13
    let h31 := ((((h1.here).down h4).down h6).down h10).down h13
    let h34 := ((h6.here).down h10).down h13
    let h35 := (((Built.sim_Pipeline_Result.localize h13.plus).call h18).call h31).call h34
    let h37 := h13.any (((((Live.append (Area.nat.localize h13.plus)).call h19).call (h13.here)).is h24).and h35)
    exact Live.close (h1.lam (h4.lam (h6.lam (h10.any h37))))
  decide

theorem Built.sim_Pipeline_Tail : Built (@TreeColors.Pipeline.Tail) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := (Area.nat.localize h3.plus).list
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h20 := (h6.here).down h8
    let h21 := ((Built.sim_Pipeline_Output.localize h8.plus).call ((((h1.here).down h3).down h6).down h8)).call h20
    let h24 := h8.any ((((Built.upto.localize h8.plus).call (((h3.here).down h6).down h8)).call h9).and (h21.call h9))
    exact Live.close (h1.lam (h3.lam (h6.lam h24)))
  decide

theorem Built.sim_Pipeline_digits : Built (@TreeColors.Pipeline.digits) (100000000000000000) := by
  apply Built.grow
  · exact Live.close ((Built.range.localize (fun _ : Unit => digit 0)).call (Live.nat 16 (fun _ : Unit => digit 0)))
  decide

theorem Built.sim_Pipeline_Safe : Built (@TreeColors.Pipeline.Safe) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h9 := Built.power.localize h5.plus
    let h10 := Live.nat 2 h5.plus
    let h13 := ((h1.here).down h3).down h5
    let h21 := (Live.sim_Lot_mass (Area.nat.localize h5.plus)).call (Built.sim_Pipeline_digits.localize h5.plus)
    let h27 := (h21.call h6).call (((Built.sim_Pipeline_Tail.localize h5.plus).call h13).call ((h3.here).down h5))
    let h28 := ((Built.mul.localize h5.plus).call ((h9.call h10).call ((h9.call h13).call h10))).call h27
    let h34 := h5.every (((Built.upto.localize h5.plus).call h28).call ((h9.call (Live.nat 16 h5.plus)).call h6))
    exact Live.close (h1.lam (h3.lam h34))
  decide

theorem Built.sim_Pipeline_quantile : Built (@TreeColors.Pipeline.quantile) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := h1.lam ((Built.mini.localize h1.plus).call ((Built.sim_Pipeline_Safe.localize h1.plus).call (h1.here)))
    exact Live.close h7
  decide

theorem Built.sim_thirtyFifthEntry : Built (@TreeColors.thirtyFifthEntry) (100000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtyFourthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Pipeline_quantile.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory35 : 2^TreeColors.thirtyFifthEntry < capacitor :=
  affordable Built.sim_thirtyFifthEntry (q:=200) (by decide) (by decide)

end
end Kinetic
