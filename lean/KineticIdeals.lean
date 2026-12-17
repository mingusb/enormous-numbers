import KineticSamples

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.exor : Built (@Bool.xor) (10000) := by
  apply Built.grow
  · let h1 := Area.bool.localize (fun _ : Unit => digit 0)
    let h3 := Area.bool.localize h1.plus
    let h10 := h3.lam ((((h1.here).down h3).is (h3.here)).ite (Built.b0.localize h3.plus) (Built.b1.localize h3.plus))
    refine Live.close (Live.congr (h1.lam h10) ?_)
    intro _;funext p q;cases p <;> cases q <;> rfl
  decide

theorem Built.conjunction : Built (@Bool.and) (10000) := by
  apply Built.grow
  · let h1 := Area.bool.localize (fun _ : Unit => digit 0)
    let h3 := Area.bool.localize h1.plus
    let h10 := h3.lam ((((h1.here).down h3).is (Built.b1.localize h3.plus)).ite (h3.here) (Built.b0.localize h3.plus))
    refine Live.close (Live.congr (h1.lam h10) ?_)
    intro _;funext p q;cases p <;> rfl
  decide

theorem Built.inverse : Built (@Bool.not) (10000) := by
  apply Built.grow
  · let h1 := Area.bool.localize (fun _ : Unit => digit 0)
    let h3 := Built.b1.localize h1.plus
    refine Live.close (Live.congr (h1.lam (((h1.here).is h3).ite (Built.b0.localize h1.plus) h3)) ?_)
    intro _;funext p;cases p <;> rfl
  decide

theorem Live.conditional {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @cond (A i)) (10000*u0 + 10000) := by
  apply Live.bump
  · let h1 := Area.bool.localize e
    let h3 := zA.down h1
    let h5 := h3.down h3
    let h12 := ((((h1.here).down h3).down h5).is (Built.b1.localize h5.plus)).ite ((h3.here).down h5) (h5.here)
    refine Live.congr (h1.lam (h3.lam (h5.lam h12))) ?_
    intro i;funext p x y;cases p <;> rfl
  omega

theorem Built.sim_Ideals_add : Built (@TreeColors.Ideals.add) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h7 := ((h2.bounded).arr (Area.nat.localize h1.plus)).arr (Area.bool.localize h1.plus)
    let h9 := h2.down h7
    let h14 := ((h9.bounded).arr (Area.nat.localize h7.plus)).arr (Area.bool.localize h7.plus)
    let h19 := ((h9.down h14).bounded).arr (Area.nat.localize h14.plus)
    let h20 := h19.here
    let h27 := ((h14.here).down h19).call h20
    let h29 := h19.lam (((Built.exor.localize h19.plus).call ((((h7.here).down h14).down h19).call h20)).call h27)
    exact Live.close (h1.lam (h7.lam (h14.lam h29)))
  decide

theorem Built.sim_Ideals_gap : Built (@TreeColors.Ideals.gap) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := (h2.bounded).arr (Area.nat.localize h1.plus)
    let h7 := h2.down h5
    let h10 := (h7.bounded).arr (Area.nat.localize h5.plus)
    let h13 := (h7.down h10).bounded
    let h14 := h13.here
    let h21 := ((h10.here).down h13).call h14
    let h23 := h13.lam (((Built.sub.localize h13.plus).call ((((h5.here).down h10).down h13).call h14)).call h21)
    exact Live.close (h1.lam (h5.lam (h10.lam h23)))
  decide

theorem Built.sim_Ideals_shift : Built (@TreeColors.Ideals.shift) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := (h2.bounded).arr (Area.nat.localize h1.plus)
    let h7 := h2.down h5
    let h12 := ((h7.bounded).arr (Area.nat.localize h5.plus)).arr (Area.bool.localize h5.plus)
    let h14 := h7.down h12
    let h17 := (h14.bounded).arr (Area.nat.localize h12.plus)
    let h18 := h17.here
    let h20 := h14.down h17
    let h23 := ((h5.here).down h12).down h17
    let h31 := ((h12.here).down h17).call ((((Built.sim_Ideals_gap.localize h17.plus).call h20).call h18).call h23)
    let h32 := Built.b0.localize h17.plus
    let h34 := h17.lam (((((Built.sim_Vectors_Fits.localize h17.plus).call h20).call h23).call h18).ite h31 h32)
    exact Live.close (h1.lam (h5.lam (h12.lam h34)))
  decide

theorem Built.sim_Ideals_Span : Built (@TreeColors.Ideals.Span) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h8 := Area.prop.localize h1.plus
    let h9 := (((h2.bounded).arr (Area.nat.localize h1.plus)).arr (Area.bool.localize h1.plus)).arr h8
    let h11 := h2.down h9
    let h16 := ((h11.bounded).arr (Area.nat.localize h9.plus)).arr (Area.bool.localize h9.plus)
    let h18 := h11.down h16
    let h24 := Area.prop.localize h16.plus
    let h25 := (((h18.bounded).arr (Area.nat.localize h16.plus)).arr (Area.bool.localize h16.plus)).arr h24
    let h26 := h25.here
    let h27 := h18.down h25
    let h30 := (h27.bounded).arr (Area.nat.localize h25.plus)
    let h31 := h30.here
    let h36 := h30.arr (Area.bool.localize h25.plus)
    let h37 := h36.here
    let h42 := h26.down h36
    let h46 := h27.down h36
    let h49 := (h46.bounded).arr (Area.nat.localize h36.plus)
    let h51 := h49.arr (Area.bool.localize h36.plus)
    let h52 := h51.here
    let h53 := h42.down h51
    let h54 := h37.down h51
    let h62 := h53.call ((((Built.sim_Ideals_add.localize h51.plus).call (h46.down h51)).call h54).call h52)
    let h68 := h42.down h49
    let h69 := h37.down h49
    let h76 := h68.call ((((Built.sim_Ideals_shift.localize h49.plus).call (h46.down h49)).call (h49.here)).call h69)
    let h82 := (h36.every (h49.every ((h68.call h69).imp h76))).imp (h26.call ((h16.here).down h25))
    let h83 := (h36.every (h51.every ((h53.call h54).imp ((h53.call h52).imp h62)))).imp h82
    let h84 := (h36.every ((((((h9.here).down h16).down h25).down h36).call h37).imp (h42.call h37))).imp h83
    refine Live.close (Live.congr (h1.lam (h9.lam (h16.lam (h25.every ((h26.call (h30.lam (Built.b0.localize h30.plus))).imp h84))))) ?_)
    intro _
    funext b0 b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Ideals.Span b0 b1) (@TreeColors.Ideals.Span.nil b0 b1) (@TreeColors.Ideals.Span.gen
        b0 b1) (@TreeColors.Ideals.Span.sum b0 b1) (@TreeColors.Ideals.Span.mul b0 b1)
    intro m r h0 h1 h2 h3
    induction m with
    | @nil => exact h0
    | @gen x0 x1 => exact h1 x0 x1
    | @sum x0 x1 _x2 _x3 ih0 ih1 => exact h2 x0 x1 ih0 ih1
    | @mul x0 x1 _x2 ih0 => exact h3 x0 x1 ih0
  decide

theorem Built.sim_Ideals_Small : Built (@TreeColors.Ideals.Small) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h1.here).down h3
    let h10 := ((h5.bounded).arr (Area.nat.localize h3.plus)).arr (Area.bool.localize h3.plus)
    let h12 := h5.down h10
    let h15 := (h12.bounded).arr (Area.nat.localize h10.plus)
    let h16 := h15.here
    let h26 := ((Built.sim_Vectors_Box.localize h15.plus).call (h12.down h15)).call (((h3.here).down h10).down h15)
    let h29 := h15.every (((((h10.here).down h15).call h16).is (Built.b1.localize h15.plus)).imp (h26.call h16))
    exact Live.close (h1.lam (h3.lam (h10.lam h29)))
  decide

theorem Built.sim_Ideals_Past : Built (@TreeColors.Ideals.Past) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h3 := Area.nat.localize h1.plus
    let h8 := h3.arr (((h2.bounded).arr h3).arr (Area.bool.localize h1.plus))
    let h10 := Area.nat.localize h8.plus
    let h18 := ((((h2.down h8).down h10).bounded).arr (Area.nat.localize h10.plus)).arr (Area.bool.localize h10.plus)
    let h20 := Area.nat.localize h18.plus
    let h21 := h20.here
    let h32 := (((((h8.here).down h10).down h18).down h20).call h21).is ((h18.here).down h20)
    let h34 := h20.any ((((Built.less.localize h20.plus).call h21).call (((h10.here).down h18).down h20)).and h32)
    exact Live.close (h1.lam (h8.lam (h10.lam (h18.lam h34))))
  decide

theorem Built.sim_Ideals_Chain : Built (@TreeColors.Ideals.Chain) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := ((h1.here).down h3).down h5
    let h14 := h7.arr (((h9.bounded).arr h7).arr (Area.bool.localize h5.plus))
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.here
    let h25 := (h9.down h14).down h16
    let h32 := ((Built.add.localize h16.plus).call ((((h3.here).down h5).down h14).down h16)).call h17
    let h34 := (h14.here).down h16
    let h35 := h34.call h17
    let h42 := (((Built.sim_Ideals_Past.localize h16.plus).call h25).call h34).call h17
    let h45 := ((((Built.sim_Ideals_Span.localize h16.plus).call h25).call h42).call h35).neg
    let h46 := ((((Built.sim_Ideals_Small.localize h16.plus).call h25).call h32).call h35).and h45
    let h48 := h16.every ((((Built.less.localize h16.plus).call h17).call (((h5.here).down h14).down h16)).imp h46)
    exact Live.close (h1.lam (h3.lam (h5.lam (h14.lam h48))))
  decide

theorem Built.sim_Ideals_run : Built (@TreeColors.Ideals.run) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := Area.nat.localize h3.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := ((h1.here).down h3).down h6
    let h15 := h8.arr (((h10.bounded).arr h8).arr (Area.bool.localize h6.plus))
    let h22 := ((Built.sim_Ideals_Chain.localize h15.plus).call (h10.down h15)).call (((h3.here).down h6).down h15)
    let h28 := (Built.peak.localize h3.plus).call (h6.lam (h15.any ((h22.call ((h6.here).down h15)).call (h15.here))))
    exact Live.close (h1.lam (h3.lam h28))
  decide

theorem Live.sim_Lot_tally {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Lot.tally (A i)) (100000000000*u0 + 100000000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h3 := zA.down h1
    let h5 := h3.arr (Area.prop.localize h1.plus)
    let h7 := h3.down h5
    let h17 := h7.lam ((((h5.here).down h7).call (h7.here)).ite (Live.nat 1 h7.plus) (Live.nat 0 h7.plus))
    exact (h1.lam (h5.lam (((Live.sim_Lot_sum h7).call ((h1.here).down h5)).call h17)))
  omega

theorem Built.sim_Wire_masked : Built (@TreeColors.Wire.masked) (100000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.bool.localize (fun _ : Unit => digit 0))
    let h7 := (Area.nat.localize h3.plus).arr (Area.bool.localize h3.plus)
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h17 := ((h7.here).down h9).call h10
    let h19 := h9.lam (((Built.conjunction.localize h9.plus).call ((((h3.here).down h7).down h9).call h10)).call h17)
    exact Live.close (h3.lam (h7.lam h19))
  decide

theorem Built.sim_Wire_Correct : Built (@TreeColors.Wire.Correct) (1000000000000000000) := by
  apply Built.grow
  · let h2 := Area.bool.localize (fun _ : Unit => digit 0)
    let h4 := ((Area.nat.localize (fun _ : Unit => digit 0)).arr h2).arr h2
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h12 := h8.arr ((h8.arr (Area.bool.localize h6.plus)).arr h8)
    let h14 := Area.nat.localize h12.plus
    let h15 := Area.bool.localize h12.plus
    let h19 := h14.arr (h14.arr ((h14.arr h15).arr h15))
    let h23 := (Area.nat.localize h19.plus).arr (Area.bool.localize h19.plus)
    let h27 := (Area.nat.localize h23.plus).arr (Area.bool.localize h23.plus)
    let h30 := Built.mul.localize h27.plus
    let h36 := ((((h6.here).down h12).down h19).down h23).down h27
    let h41 := Area.nat.localize h27.plus
    let h46 := h41.here
    let h57 := ((h23.here).down h27).down h41
    let h58 := ((((((h12.here).down h19).down h23).down h27).down h41).call h46).call h57
    let h60 := (h27.here).down h41
    let h70 := ((Built.sim_Wire_masked.localize h41.plus).call h57).call h60
    let h71 := (((((((h4.here).down h6).down h12).down h19).down h23).down h27).down h41).call h70
    let h73 := h41.lam ((((((((h19.here).down h23).down h27).down h41).call h46).call h58).call h60).is h71)
    let h74 := ((Live.sim_Lot_tally h41).call ((Built.range.localize h27.plus).call h36)).call h73
    let h75 := (h30.call (Live.nat 8 h27.plus)).call h74
    let h77 := h27.every (((Built.upto.localize h27.plus).call ((h30.call (Live.nat 7 h27.plus)).call h36)).call h75)
    exact Live.close (h4.lam (h6.lam (h12.lam (h19.lam (h23.every h77)))))
  decide

theorem Built.sim_Wire_Works : Built (@TreeColors.Wire.Works) (10000000000000000000) := by
  apply Built.grow
  · let h2 := Area.bool.localize (fun _ : Unit => digit 0)
    let h4 := ((Area.nat.localize (fun _ : Unit => digit 0)).arr h2).arr h2
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h14 := Area.nat.localize h8.plus
    let h18 := h14.arr ((h14.arr (Area.bool.localize h8.plus)).arr h14)
    let h20 := Area.nat.localize h18.plus
    let h21 := Area.bool.localize h18.plus
    let h25 := h20.arr (h20.arr ((h20.arr h21).arr h21))
    let h27 := Area.nat.localize h25.plus
    let h31 := (Area.nat.localize h27.plus).arr (Area.bool.localize h27.plus)
    let h34 := (h18.here).down h25
    let h39 := (((h34.down h27).down h31).call ((h27.here).down h31)).call (h31.here)
    let h48 := (((((h6.here).down h8).down h18).down h25).down h27).down h31
    let h49 := ((Built.power.localize h31.plus).call (Live.nat 2 h31.plus)).call h48
    let h58 := (Built.sim_Wire_Correct.localize h25.plus).call (((((h4.here).down h6).down h8).down h18).down h25)
    let h63 := ((h58.call ((h9.down h18).down h25)).call h34).call (h25.here)
    let h65 := h25.any ((h27.every (h31.every (((Built.less.localize h31.plus).call h39).call h49))).and h63)
    let h69 := h6.lam (h8.any ((((Built.less.localize h8.plus).call (Live.nat 0 h8.plus)).call h9).and (h18.any h65)))
    exact Live.close (h4.lam h69)
  decide

theorem Built.sim_Wire_Enough : Built (@TreeColors.Wire.Enough) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := Area.bool.localize h3.plus
    let h8 := ((Area.nat.localize h3.plus).arr h6).arr h6
    let h9 := h8.here
    let h18 := ((Built.sim_Wire_Works.localize h8.plus).call h9).call ((h3.here).down h8)
    let h19 := (((Built.sim_Suite_Allowed.localize h8.plus).call (((h1.here).down h3).down h8)).call h9).imp h18
    exact Live.close (h1.lam (h3.lam (h8.every h19)))
  decide

theorem Built.sim_Wire_bits : Built (@TreeColors.Wire.bits) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call ((Built.sim_Wire_Enough.localize h1.plus).call (h1.here))))
  decide

theorem Built.sim_Stair_Contains : Built (@TreeColors.Stair.Contains) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h6 := ((h2.bounded).arr (Area.nat.localize h1.plus)).list
    let h8 := h2.down h6
    let h12 := ((h8.bounded).arr (Area.nat.localize h6.plus)).list
    let h14 := h8.down h12
    let h17 := (h14.bounded).arr (Area.nat.localize h12.plus)
    let h18 := h17.here
    let h19 := h14.down h17
    let h22 := (h19.bounded).arr (Area.nat.localize h17.plus)
    let h27 := h22.here
    let h28 := h19.down h22
    let h35 := (((h6.here).down h12).down h17).down h22
    let h42 := (((Built.sim_Vectors_Fits.localize h22.plus).call h28).call h27).call (h18.down h22)
    let h44 := h22.any ((((Live.mem ((h28.bounded).arr (Area.nat.localize h22.plus))).call h35).call h27).and h42)
    let h49 := h1.lam (h6.lam (h12.lam (h17.every ((((Live.mem h22).call ((h12.here).down h17)).call h18).imp h44))))
    exact Live.close h49
  decide

theorem Built.sim_Stair_Small : Built (@TreeColors.Stair.Small) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h1.here).down h3
    let h9 := ((h5.bounded).arr (Area.nat.localize h3.plus)).list
    let h10 := h9.here
    let h11 := h5.down h9
    let h14 := (h11.bounded).arr (Area.nat.localize h9.plus)
    let h22 := (h3.here).down h9
    let h24 := h14.here
    let h25 := h11.down h14
    let h37 := (((Built.sim_Vectors_Box.localize h14.plus).call h25).call (h22.down h14)).call h24
    let h38 := (((Live.mem ((h25.bounded).arr (Area.nat.localize h14.plus))).call (h10.down h14)).call h24).imp h37
    let h40 := (((Built.upto.localize h9.plus).call ((Live.length h14).call h10)).call h22).and (h14.every h38)
    exact Live.close (h1.lam (h3.lam (h9.lam (((h10.is (Live.nil h14)).neg).and h40))))
  decide

theorem Built.sim_Stair_run : Built (@TreeColors.Stair.run) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h1.here).down h3
    let h7 := Area.nat.localize h3.plus
    let h12 := (Built.sim_Stair_Contains.localize h3.plus).call h5
    let h21 := ((Built.add.localize h7.plus).call ((h3.here).down h7)).call (h7.here)
    let h23 := h7.lam (((Built.sim_Stair_Small.localize h7.plus).call (h5.down h7)).call h21)
    exact Live.close (h1.lam (h3.lam (((Live.sim_record (((h5.bounded).arr h7).list)).call h12).call h23)))
  decide

theorem Built.sim_twentiethEntry : Built (@TreeColors.twentiethEntry) (100000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_nineteenthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Ideals_run.localize (fun _ : Unit => digit 0)).call h2).call h2)
  decide

theorem Built.sim_twentyFirstEntry : Built (@TreeColors.twentyFirstEntry) (1000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentiethEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Wire_bits.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_twentySecondEntry : Built (@TreeColors.twentySecondEntry) (10000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentyFirstEntry.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Stair_run.localize (fun _ : Unit => digit 0)).call h2).call h2)
  decide

theorem victory22 : 2^TreeColors.twentySecondEntry < capacitor :=
  affordable Built.sim_twentySecondEntry (q:=148) (by decide) (by decide)

end
end Kinetic
