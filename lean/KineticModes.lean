import KineticSeriesTools

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Series_mark : Built (@TreeColors.Series.mark) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.here
    let h8 := Area.nat.localize h2.plus
    let h9 := h8.here
    let h10 := h3.down h8
    let h15 := (Built.add.localize h8.plus).call h9
    let h24 := ((Built.mul.localize h8.plus).call (h15.call (Live.nat 2 h8.plus))).call (h10.call h9)
    let h25 := ((Built.sim_Vectors_finish.localize h8.plus).call (h15.call (Live.nat 1 h8.plus))).call h24
    let h28 := ((h3.call (Live.nat 0 h2.plus)).is (Live.nat 1 h2.plus)).and (h8.every ((h10.call (h9.succ)).is h25))
    refine Live.close (Live.solve (h2.lam h28) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Series.mark.eq_1,t0]
      | succ m ih => rw [TreeColors.Series.mark.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Series.mark.eq_1,@TreeColors.Series.mark.eq_2⟩
  decide

theorem Built.sim_Series_ways : Built (@TreeColors.Series.ways) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h8 := h7.here
    let h9 := Live.nat 0 h7.plus
    let h15 := h4.down h7
    let h18 := Area.nat.localize h7.plus
    let h19 := h18.here
    let h21 := Area.nat.localize h18.plus
    let h26 := (Built.sim_Series_mark.localize h21.plus).call (h21.here)
    let h28 := h19.down h21
    let h37 := ((Built.sub.localize h21.plus).call h28).call h26
    let h38 := (((h15.down h18).down h21).call ((h8.down h18).down h21)).call h37
    let h41 := h21.lam ((((Built.upto.localize h21.plus).call h26).call h28).ite h38 (Live.nat 0 h21.plus))
    let h47 := ((Built.add.localize h18.plus).call h19).call (Live.nat 1 h18.plus)
    let h49 := ((Live.map h21 h21).call h41).call ((Built.range.localize h18.plus).call h47)
    let h53 := h7.every ((h15.call (h8.succ)).is (h18.lam ((Built.sum.localize h18.plus).call h49)))
    let h55 := h3.lam (((h4.call (Live.nat 0 h3.plus)).is (h7.lam ((h8.is h9).ite (Live.nat 1 h7.plus) h9))).and h53)
    refine Live.close (Live.solve h55 ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Series.ways.eq_1,t0]
      | succ m ih => rw [TreeColors.Series.ways.eq_2,t1];simp only [ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Series.ways.eq_1,@TreeColors.Series.ways.eq_2⟩
  decide

theorem Built.sim_Series_part : Built (@TreeColors.Series.part) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.prod h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h7 := Area.nat.localize h4.plus
    let h9 := (h2.here).down h4
    let h10 := (Live.fst h7 h7).call h9
    let h19 := ((Built.sub.localize h4.plus).call h5).call h10
    let h20 := ((Built.sim_Series_ways.localize h4.plus).call ((Live.snd h7 h7).call h9)).call h19
    exact Live.close (h2.lam (h4.lam ((((Built.upto.localize h4.plus).call h10).call h5).ite h20 (Live.nat 0 h4.plus))))
  decide

theorem Built.sim_Series_coeff : Built (@TreeColors.Series.coeff) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (h1.prod h1).list
    let h5 := Area.nat.localize h3.plus
    let h8 := (h5.prod h5).arr (Area.int.localize h3.plus)
    let h10 := Area.nat.localize h8.plus
    let h13 := Area.nat.localize h10.plus
    let h14 := h13.prod h13
    let h17 := h14.here
    let h27 := ((Built.sim_Series_part.localize h14.plus).call h17).call ((h10.here).down h14)
    let h28 := (Built.sim_Int_ofNat.localize h14.plus).call h27
    let h30 := h14.lam (((Built.int_mul.localize h14.plus).call ((((h8.here).down h10).down h14).call h17)).call h28)
    let h34 := ((Live.map h14 (Area.int.localize h10.plus)).call h30).call (((h3.here).down h8).down h10)
    exact Live.close (h3.lam (h8.lam (h10.lam ((Built.int_sum.localize h10.plus).call h34))))
  decide

theorem Built.sim_Series_Fits : Built (@TreeColors.Series.Fits) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h3.prod h3).list
    let h7 := Area.nat.localize h5.plus
    let h10 := (h7.prod h7).arr (Area.int.localize h5.plus)
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.prod h12
    let h15 := (h5.here).down h10
    let h23 := ((h1.here).down h5).down h10
    let h26 := ((Built.add.localize h10.plus).call h23).call (Live.nat 1 h10.plus)
    let h28 := h13.here
    let h29 := Area.nat.localize h13.plus
    let h34 := ((Live.mem (h29.prod h29)).call (h15.down h13)).call h28
    let h37 := Live.nat 0 h13.plus
    let h52 := ((((h10.here).down h13).call h28).is ((Built.sim_Int_ofNat.localize h13.plus).call h37)).neg
    let h53 := (((Built.upto.localize h13.plus).call ((Live.snd h29 h29).call h28)).call (h23.down h13)).and h52
    let h56 := (h13.any (h34.and (((Live.fst h29 h29).call h28).is h37))).and (h13.every (h34.imp h53))
    let h57 := (((Built.upto.localize h10.plus).call ((Live.length h13).call h15)).call h26).and h56
    exact Live.close (h1.lam (h5.lam (h10.lam (((Live.nodup h13).call h15).and h57))))
  decide

theorem Built.sim_Series_Silent : Built (@TreeColors.Series.Silent) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := (h5.prod h5).list
    let h9 := Area.nat.localize h7.plus
    let h12 := (h9.prod h9).arr (Area.int.localize h7.plus)
    let h13 := h12.here
    let h19 := (h7.here).down h12
    let h20 := ((Built.sim_Series_Fits.localize h12.plus).call ((((h1.here).down h3).down h7).down h12)).call h19
    let h22 := Area.nat.localize h12.plus
    let h23 := h22.here
    let h35 := (((Built.sim_Series_coeff.localize h22.plus).call (h19.down h22)).call (h13.down h22)).call h23
    let h39 := h35.is ((Built.sim_Int_ofNat.localize h22.plus).call (Live.nat 0 h22.plus))
    let h40 := (((Built.less.localize h22.plus).call h23).call ((((h3.here).down h7).down h12).down h22)).imp h39
    exact Live.close (h1.lam (h3.lam (h7.any (h12.any ((h20.call h13).and (h22.every h40))))))
  decide

theorem Built.sim_Series_order : Built (@TreeColors.Series.order) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := h1.lam ((Built.peak.localize h1.plus).call ((Built.sim_Series_Silent.localize h1.plus).call (h1.here)))
    exact Live.close h7
  decide

theorem Built.sim_thirtyNinthEntry : Built (@TreeColors.thirtyNinthEntry) (1000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtyEighthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Series_order.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory39 : 2^TreeColors.thirtyNinthEntry < capacitor :=
  affordable Built.sim_thirtyNinthEntry (q:=216) (by decide) (by decide)

theorem Built.sim_Modes_total : Built (@TreeColors.Modes.total) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := ((Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)).arr (Area.int.localize h1.plus)
    let h14 := Live.map ((Area.nat.localize h7.plus).arr (Area.bool.localize h7.plus)) (Area.int.localize h7.plus)
    let h19 := (h14.call (h7.here)).call ((Built.sim_Suite_inputs.localize h7.plus).call ((h1.here).down h7))
    exact Live.close (h1.lam (h7.lam ((Built.int_sum.localize h7.plus).call h19)))
  decide

theorem Built.sim_Modes_dim : Built (@TreeColors.Modes.dim) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Built.sim_Int_ofNat.localize h1.plus).call (Live.nat 2 h1.plus)
    exact Live.close (h1.lam (((Built.int_power.localize h1.plus).call h6).call (h1.here)))
  decide

theorem Built.sim_Modes_dot : Built (@TreeColors.Modes.dot) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := ((Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)).arr (Area.int.localize h1.plus)
    let h13 := ((Area.nat.localize h7.plus).arr (Area.bool.localize h7.plus)).arr (Area.int.localize h7.plus)
    let h21 := (Area.nat.localize h13.plus).arr (Area.bool.localize h13.plus)
    let h22 := h21.here
    let h29 := ((h13.here).down h21).call h22
    let h31 := h21.lam (((Built.int_mul.localize h21.plus).call ((((h7.here).down h13).down h21).call h22)).call h29)
    let h33 := h13.lam (((Built.sim_Modes_total.localize h13.plus).call (((h1.here).down h7).down h13)).call h31)
    exact Live.close (h1.lam (h7.lam h33))
  decide

theorem Built.sim_Modes_Span : Built (@TreeColors.Modes.Span) (10000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.bool.localize (fun _ : Unit => digit 0))
    let h6 := (h3.arr (Area.int.localize (fun _ : Unit => digit 0))).list
    let h12 := ((Area.nat.localize h6.plus).arr (Area.bool.localize h6.plus)).arr (Area.int.localize h6.plus)
    let h18 := ((Area.nat.localize h12.plus).arr (Area.bool.localize h12.plus)).arr (Area.int.localize h12.plus)
    let h22 := (h18.list).arr (h18.arr (Area.prop.localize h12.plus))
    let h23 := h22.here
    let h26 := (Area.nat.localize h22.plus).arr (Area.bool.localize h22.plus)
    let h28 := h26.arr (Area.int.localize h22.plus)
    let h31 := h26.here
    let h35 := h26.lam ((Built.sim_Int_ofNat.localize h26.plus).call (Live.nat 0 h26.plus))
    let h37 := h28.list
    let h43 := ((Area.nat.localize h37.plus).arr (Area.bool.localize h37.plus)).arr (Area.int.localize h37.plus)
    let h49 := ((Area.nat.localize h43.plus).arr (Area.bool.localize h43.plus)).arr (Area.int.localize h43.plus)
    let h51 := Area.int.localize h49.plus
    let h56 := (((h23.down h37).down h43).down h49).down h51
    let h59 := (((h37.here).down h43).down h49).down h51
    let h62 := ((h43.here).down h49).down h51
    let h66 := (Area.nat.localize h51.plus).arr (Area.bool.localize h51.plus)
    let h70 := (h49.here).down h51
    let h74 := h66.here
    let h81 := ((Built.int_mul.localize h66.plus).call ((h51.here).down h66)).call ((h70.down h66).call h74)
    let h86 := h66.lam (((Built.int_add.localize h66.plus).call h81).call ((h62.down h66).call h74))
    let h87 := (h56.call (((Live.cons (h66.arr (Area.int.localize h51.plus))).call h70).call h59)).call h86
    let h97 := (h23.call (((h6.here).down h12).down h22)).call ((h12.here).down h22)
    let h98 := (h37.every (h43.every (h49.every (h51.every (((h56.call h59).call h62).imp h87))))).imp h97
    refine Live.close (Live.congr (h6.lam (h12.lam (h22.every (((h23.call (Live.nil h28)).call h35).imp h98)))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Modes.Span) (@TreeColors.Modes.Span.nil) (@TreeColors.Modes.Span.add)
    intro m r h0 h1
    induction m with
    | @nil => exact h0
    | @add x0 x1 x2 x3 _x4 ih0 => exact h1 x0 x1 x2 x3 ih0
  decide

theorem Built.sim_Modes_signal : Built (@TreeColors.Modes.signal) (10000000000000000000) := by
  apply Built.grow
  · let h2 := Area.bool.localize (fun _ : Unit => digit 0)
    let h4 := ((Area.nat.localize (fun _ : Unit => digit 0)).arr h2).arr h2
    let h8 := (Area.nat.localize h4.plus).arr (Area.bool.localize h4.plus)
    let h12 := (Area.nat.localize h8.plus).arr (Area.bool.localize h8.plus)
    let h19 := ((Built.sim_Wire_masked.localize h12.plus).call ((h8.here).down h12)).call (h12.here)
    let h26 := (Built.sim_Int_ofNat.localize h12.plus).call (Live.nat 1 h12.plus)
    let h27 := (Built.int_neg.localize h12.plus).call h26
    let h29 := h12.lam ((((((h4.here).down h8).down h12).call h19).is (Built.b1.localize h12.plus)).ite h27 h26)
    exact Live.close (h4.lam (h8.lam h29))
  decide

theorem Built.sim_Modes_gain : Built (@TreeColors.Modes.gain) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h9 := ((Area.nat.localize h3.plus).arr (Area.bool.localize h3.plus)).arr (Area.int.localize h3.plus)
    let h15 := ((Area.nat.localize h9.plus).arr (Area.bool.localize h9.plus)).arr (Area.int.localize h9.plus)
    let h16 := h15.here
    let h18 := Built.int_mul.localize h15.plus
    let h24 := ((h3.here).down h9).down h15
    let h26 := h18.call ((h18.call ((Built.sim_Int_ofNat.localize h15.plus).call (Live.nat 2 h15.plus))).call h24)
    let h31 := (Built.sim_Modes_dot.localize h15.plus).call ((((h1.here).down h3).down h9).down h15)
    let h38 := (h31.call h16).call h16
    let h39 := ((Built.int_sub.localize h15.plus).call (h26.call ((h31.call ((h9.here).down h15)).call h16))).call h38
    exact Live.close (h1.lam (h3.lam (h9.lam (h15.lam h39))))
  decide

theorem Built.sim_Modes_score : Built (@TreeColors.Modes.score) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h7 := (Area.nat.localize h3.plus).arr (Area.bool.localize h3.plus)
    let h10 := h7.arr (h7.arr (Area.int.localize h3.plus))
    let h14 := (Area.nat.localize h10.plus).arr (Area.bool.localize h10.plus)
    let h17 := h14.arr (h14.arr (Area.int.localize h10.plus))
    let h22 := (((h1.here).down h3).down h10).down h17
    let h26 := (Area.nat.localize h17.plus).arr (Area.bool.localize h17.plus)
    let h27 := h26.here
    let h33 := (((h3.here).down h10).down h17).down h26
    let h37 := (((h10.here).down h17).down h26).call h27
    let h40 := ((h17.here).down h26).call h27
    let h42 := h26.lam (((((Built.sim_Modes_gain.localize h26.plus).call (h22.down h26)).call h33).call h37).call h40)
    exact Live.close (h1.lam (h3.lam (h10.lam (h17.lam (((Built.sim_Modes_total.localize h17.plus).call h22).call h42)))))
  decide

theorem Built.sim_Modes_Compressed : Built (@TreeColors.Modes.Compressed) (10000000000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.bool.localize (fun _ : Unit => digit 0))
    let h6 := h3.arr (h3.arr (Area.int.localize (fun _ : Unit => digit 0)))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.int.localize h8.plus
    let h16 := ((Area.nat.localize h10.plus).arr (Area.bool.localize h10.plus)).arr (Area.int.localize h10.plus)
    let h17 := h16.list
    let h21 := (Area.nat.localize h17.plus).arr (Area.bool.localize h17.plus)
    let h24 := h21.arr (h21.arr (Area.int.localize h17.plus))
    let h25 := h24.here
    let h29 := (Built.sim_Int_ofNat.localize h24.plus).call (Live.nat 0 h24.plus)
    let h32 := ((h10.here).down h17).down h24
    let h35 := Area.nat.localize h24.plus
    let h37 := h35.arr (Area.bool.localize h24.plus)
    let h41 := (h17.here).down h24
    let h43 := (Built.upto.localize h24.plus).call ((Live.length (h37.arr (Area.int.localize h24.plus))).call h41)
    let h54 := ((Built.sim_Modes_Span.localize h37.plus).call (h41.down h37)).call ((h25.down h37).call (h37.here))
    let h56 := h35.here
    let h58 := Built.int_mul.localize h35.plus
    let h59 := Built.sim_Int_ofNat.localize h35.plus
    let h67 := h32.down h35
    let h68 := (h58.call ((Built.sim_Modes_dim.localize h35.plus).call h56)).call h67
    let h71 := ((Built.int_power.localize h35.plus).call h68).call (Live.nat 2 h35.plus)
    let h73 := (Built.int_upto.localize h35.plus).call ((h58.call (h59.call (Live.nat 3 h35.plus))).call h71)
    let h84 := (((((h6.here).down h8).down h10).down h17).down h24).down h35
    let h87 := ((((Built.sim_Modes_score.localize h35.plus).call h56).call h67).call h84).call (h25.down h35)
    let h91 := (h37.every h54).and (h35.every (h73.call ((h58.call (h59.call (Live.nat 4 h35.plus))).call h87)))
    let h92 := (h43.call ((((h8.here).down h10).down h17).down h24)).and h91
    let h97 := h8.lam (h10.any (h17.any (h24.any ((((Built.int_less.localize h24.plus).call h29).call h32).and h92))))
    exact Live.close (h6.lam h97)
  decide

theorem Built.sim_Modes_Enough : Built (@TreeColors.Modes.Enough) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := Area.bool.localize h3.plus
    let h8 := ((Area.nat.localize h3.plus).arr h6).arr h6
    let h9 := h8.here
    let h18 := (Built.sim_Modes_Compressed.localize h8.plus).call ((Built.sim_Modes_signal.localize h8.plus).call h9)
    let h20 := h18.call ((h3.here).down h8)
    let h21 := (((Built.sim_Suite_Allowed.localize h8.plus).call (((h1.here).down h3).down h8)).call h9).imp h20
    exact Live.close (h1.lam (h3.lam (h8.every h21)))
  decide

theorem Built.sim_Modes_width : Built (@TreeColors.Modes.width) (1000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call ((Built.sim_Modes_Enough.localize h1.plus).call (h1.here))))
  decide

theorem Built.sim_fortiethEntry : Built (@TreeColors.fortiethEntry) (10000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtyNinthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Modes_width.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory40 : 2^TreeColors.fortiethEntry < capacitor :=
  affordable Built.sim_fortiethEntry (q:=220) (by decide) (by decide)

end
end Kinetic
