import KineticFilters

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Alphabet_Good : Built (@TreeColors.Alphabet.Good) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h17 := ((Built.less.localize h6.plus).call h7).call (((h1.here).down h4).down h6)
    let h20 := h4.lam (h6.every ((((Live.mem (Area.nat.localize h6.plus)).call ((h4.here).down h6)).call h7).imp h17))
    exact Live.close (h1.lam h20)
  decide

theorem Built.sim_Alphabet_Valid : Built (@TreeColors.Alphabet.Valid) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := ((Area.nat.localize h1.plus).option).list
    let h6 := h5.here
    let h7 := Area.nat.localize h5.plus
    let h13 := h7.here
    let h14 := Area.nat.localize h7.plus
    let h26 := ((Built.less.localize h7.plus).call h13).call (((h1.here).down h5).down h7)
    let h28 := h7.every ((((Live.mem (h14.option)).call (h6.down h7)).call ((Live.some h14).call h13)).imp h26)
    exact Live.close (h1.lam (h5.lam ((((Live.mem (h7.option)).call h6).call (Live.none h7)).and h28)))
  decide

theorem Built.sim_Alphabet_Fit : Built (@TreeColors.Alphabet.Fit) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (((Area.nat.localize h1.plus).option).list).list
    let h10 := ((Area.nat.localize h6.plus).option).list
    let h11 := h10.here
    let h23 := ((Built.sim_Alphabet_Valid.localize h10.plus).call (((h1.here).down h6).down h10)).call h11
    let h24 := (((Live.mem (((Area.nat.localize h10.plus).option).list)).call ((h6.here).down h10)).call h11).imp h23
    exact Live.close (h1.lam (h6.lam (h10.every h24)))
  decide

theorem Built.sim_Alphabet_fill : Built (@TreeColors.Alphabet.fill) (1000000000000) := by
  apply Built.grow
  · let h3 := ((Area.nat.localize (fun _ : Unit => digit 0)).option).list
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.option
    let h16 := h8.lam (((Live.getD (Area.nat.localize h8.plus)).call (h8.here)).call ((h5.here).down h8))
    exact Live.close (h3.lam (h5.lam (((Live.map h8 h7).call h16).call ((h3.here).down h5))))
  decide

theorem Built.sim_Alphabet_width : Built (@TreeColors.Alphabet.width) (10000000000000) := by
  apply Built.grow
  · let h4 := (((Area.nat.localize (fun _ : Unit => digit 0)).option).list).list
    let h7 := (Area.nat.localize h4.plus).option
    exact Live.close (h4.lam ((Live.length h7).call ((Live.flatten h7).call (h4.here))))
  decide

theorem Built.sim_Alphabet_spread : Built (@TreeColors.Alphabet.spread) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := h1.list
    let h7 := (((h1.option).list).list).arr (h5.arr h5)
    let h8 := h7.here
    let h11 := ((Area.nat.localize h7.plus).option).list
    let h16 := (((Area.nat.localize h11.plus).option).list).list
    let h18 := Area.nat.localize h16.plus
    let h21 := (Area.nat.localize h18.plus).list
    let h22 := h21.here
    let h26 := (((h8.down h11).down h16).down h18).down h21
    let h27 := Area.nat.localize h21.plus
    let h33 := (((h11.here).down h16).down h18).down h21
    let h36 := ((h16.here).down h18).down h21
    let h40 := (h18.here).down h21
    let h42 := ((Live.cons h27).call h40).call h22
    let h50 := (h26.call h36).call h22
    let h51 := ((Live.append h27).call (((Built.sim_Alphabet_fill.localize h21.plus).call h33).call h40)).call h50
    let h53 := h21.every (((h26.call (((Live.cons ((h27.option).list)).call h33).call h36)).call h42).is h51)
    let h57 := h11.list
    let h60 := (Area.nat.localize h57.plus).list
    let h61 := h60.here
    let h62 := Area.nat.localize h60.plus
    let h64 := (h62.option).list
    let h69 := (((Area.nat.localize h64.plus).option).list).list
    let h71 := Area.nat.localize h69.plus
    let h74 := (Area.nat.localize h71.plus).list
    let h76 := (h57.here).down h60
    let h81 := Area.nat.localize h74.plus
    let h90 := ((h69.here).down h71).down h74
    let h91 := ((Live.cons ((h81.option).list)).call ((((h64.here).down h69).down h71).down h74)).call h90
    let h100 := ((Live.cons h81).call ((h71.here).down h74)).call (h74.here)
    let h103 := (((((h61.down h64).down h69).down h71).down h74).is h100).imp (Live.no h74.plus)
    let h107 := h69.every (h71.every (h74.every ((((((h76.down h64).down h69).down h71).down h74).is h91).imp h103)))
    let h116 := h60.every ((h64.every h107).imp (((((h8.down h57).down h60).call h76).call h61).is (Live.nil h62)))
    refine Live.close (Live.solve (h7.lam ((h11.every (h16.every (h18.every h53))).and (h57.every h116))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext s w
      induction s generalizing w with
      | nil => symm;apply v;intros;contradiction
      | cons l s ih =>
        cases w with
        | nil => symm;apply v;intros;contradiction
        | cons i w => rw [TreeColors.Alphabet.spread,u,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Alphabet.spread.eq_1,@TreeColors.Alphabet.spread.eq_2⟩
  decide

theorem Built.sim_Alphabet_pair : Built (@TreeColors.Alphabet.pair) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Built.add.localize h3.plus
    let h7 := (h1.here).down h3
    let h9 := (h5.call h7).call (h3.here)
    let h15 := Live.nat 1 h3.plus
    let h17 := h3.lam ((h5.call ((h5.call (((Built.mul.localize h3.plus).call h9).call h9)).call h7)).call h15)
    exact Live.close (h1.lam h17)
  decide

theorem Built.sim_Alphabet_encode : Built (@TreeColors.Alphabet.encode) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (h1.list).arr h1
    let h4 := h3.here
    let h5 := Area.nat.localize h3.plus
    let h12 := (Area.nat.localize h5.plus).list
    let h13 := h12.here
    let h15 := (h4.down h5).down h12
    let h18 := (h5.here).down h12
    let h25 := ((Built.sim_Alphabet_pair.localize h12.plus).call h18).call (h15.call h13)
    let h28 := h5.every (h12.every ((h15.call (((Live.cons (Area.nat.localize h12.plus)).call h18).call h13)).is h25))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nil h5)).is (Live.nat 0 h3.plus)).and h28)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext w
      induction w with
      | nil => exact u.symm
      | cons x l ih => rw [TreeColors.Alphabet.encode,v,ih]
    rintro rfl
    exact ⟨@TreeColors.Alphabet.encode.eq_1,@TreeColors.Alphabet.encode.eq_2⟩
  decide

theorem Built.sim_Alphabet_menu : Built (@TreeColors.Alphabet.menu) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h9 := (Built.range.localize h3.plus).call ((h1.here).down h3)
    exact Live.close (h1.lam (h3.lam (((Live.sim_words (Area.nat.localize h3.plus)).call h9).call (h3.here))))
  decide

theorem Built.sim_Alphabet_Tower : Built (@TreeColors.Alphabet.Tower) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h7 := h3.arr (((h3.option).list).list)
    let h8 := h7.here
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h15 := h8.down h9
    let h16 := h15.call h10
    let h18 := h9.every (((Built.sim_Alphabet_Fit.localize h9.plus).call (((h1.here).down h7).down h9)).call h16)
    let h20 := Live.nat 0 h7.plus
    let h27 := ((Built.less.localize h7.plus).call h20).call ((Live.length ((h9.option).list)).call (h8.call h20))
    let h40 := h15.call (((Built.add.localize h9.plus).call h10).call (Live.nat 1 h9.plus))
    let h41 := (Live.length (((Area.nat.localize h9.plus).option).list)).call h40
    let h42 := ((Built.less.localize h9.plus).call ((Built.sim_Alphabet_width.localize h9.plus).call h16)).call h41
    exact Live.close (h1.lam (h7.lam (h18.and (h27.and (h9.every h42)))))
  decide

theorem Built.sim_Alphabet_depths : Built (@TreeColors.Alphabet.depths) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := h1.arr (((h1.option).list).list)
    let h7 := Area.nat.localize h5.plus
    let h14 := h5.lam (h7.lam ((Built.sim_Alphabet_width.localize h7.plus).call (((h5.here).down h7).call (h7.here))))
    exact Live.close h14
  decide

theorem Built.sim_Alphabet_options : Built (@TreeColors.Alphabet.options) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (((Area.nat.localize h1.plus).option).list).list
    let h7 := h6.here
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.list
    let h11 := h9.here
    let h14 := h7.down h9
    let h16 := ((Built.sim_Alphabet_spread.localize h9.plus).call h14).call h11
    let h22 := (h1.here).down h6
    let h26 := Area.nat.localize h9.plus
    let h33 := ((Live.length h26).call h11).is ((Live.length ((h26.option).list)).call h14)
    let h35 := ((((Built.sim_Alphabet_Good.localize h9.plus).call (h22.down h9)).call h11).and h33).decideProp
    let h44 := ((Built.sim_Alphabet_menu.localize h6.plus).call h22).call ((Live.length ((h8.option).list)).call h7)
    let h45 := ((Live.filter h9).call (h9.lam h35)).call h44
    let h46 := ((Live.map h9 h8).call (h9.lam ((Built.sim_Alphabet_encode.localize h9.plus).call h16))).call h45
    exact Live.close (h1.lam (h6.lam h46))
  decide

theorem Built.sim_Alphabet_Select : Built (@TreeColors.Alphabet.Select) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h9 := h5.arr (((h5.option).list).list)
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.arr h11
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.arr h14
    let h17 := Area.nat.localize h15.plus
    let h18 := h17.here
    let h25 := ((Built.less.localize h17.plus).call h18).call (((((h3.here).down h9).down h12).down h15).down h17)
    let h33 := (((((h1.here).down h3).down h9).down h12).down h15).down h17
    let h41 := ((((h9.here).down h12).down h15).down h17).call ((((h12.here).down h15).down h17).call h18)
    let h42 := ((Built.sim_Alphabet_options.localize h17.plus).call h33).call h41
    let h47 := h25.imp (((Live.mem (Area.nat.localize h17.plus)).call h42).call (((h15.here).down h17).call h18))
    exact Live.close (h1.lam (h3.lam (h9.lam (h12.lam (h15.lam (h17.every h47))))))
  decide

theorem Built.sim_Alphabet_Large : Built (@TreeColors.Alphabet.Large) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := (h9.list).arr h9
    let h13 := Area.nat.localize h11.plus
    let h17 := h13.arr (((h13.option).list).list)
    let h18 := h17.here
    let h24 := (((((h1.here).down h3).down h5).down h7).down h11).down h17
    let h29 := (Built.sim_Alphabet_depths.localize h17.plus).call h18
    let h35 := ((((h3.here).down h5).down h7).down h11).down h17
    let h39 := (((h5.here).down h7).down h11).down h17
    let h41 := (((Built.sim_Ramsey_demand.localize h17.plus).call h35).call h39).call h29
    let h45 := h29.call (((Built.sub.localize h17.plus).call h41).call (Live.nat 1 h17.plus))
    let h50 := Area.nat.localize h17.plus
    let h52 := Area.nat.localize h50.plus
    let h53 := h52.arr h52
    let h55 := Area.nat.localize h53.plus
    let h56 := h55.arr h55
    let h57 := h56.here
    let h59 := (h53.here).down h56
    let h65 := ((h39.down h50).down h53).down h56
    let h69 := h59.call (((Built.sub.localize h56.plus).call h65).call (Live.nat 1 h56.plus))
    let h76 := ((Built.sim_Ramsey_demand.localize h56.plus).call (((h35.down h50).down h53).down h56)).call h65
    let h80 := ((h18.down h50).down h53).down h56
    let h82 := h76.call ((Built.sim_Alphabet_depths.localize h56.plus).call h80)
    let h89 := ((Built.sim_Alphabet_Select.localize h56.plus).call (((h24.down h50).down h53).down h56)).call h65
    let h99 := ((Built.sim_Ramsey_chunk.localize h56.plus).call h65).call h57
    let h103 := ((((((h11.here).down h17).down h50).down h53).down h56).call h99).is (((h50.here).down h53).down h56)
    let h104 := (((h89.call h80).call h59).call h57).imp h103
    let h105 := (((Built.less.localize h56.plus).call h69).call h82).imp h104
    let h109 := h50.any (h53.every (h56.every (((Built.sim_Increases.localize h56.plus).call h59).imp h105)))
    let h110 := (((Built.less.localize h17.plus).call h45).call (((h7.here).down h11).down h17)).and h109
    let h113 := h11.lam (h17.any ((((Built.sim_Alphabet_Tower.localize h17.plus).call h24).call h18).and h110))
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam h113))))
  decide

theorem Built.sim_Alphabet_Counter : Built (@TreeColors.Alphabet.Counter) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h13 := (h11.list).arr h11
    let h14 := h13.here
    let h16 := (Area.nat.localize h13.plus).list
    let h24 := (((h7.here).down h9).down h13).down h16
    let h32 := (((((h1.here).down h3).down h5).down h7).down h9).down h13
    let h37 := ((((h3.here).down h5).down h7).down h9).down h13
    let h41 := (((h5.here).down h7).down h9).down h13
    let h44 := ((((Built.sim_Alphabet_Large.localize h13.plus).call h32).call h37).call h41).call ((h9.here).down h13)
    let h46 := (h44.call h14).neg
    let h47 := (h16.every (((Built.less.localize h16.plus).call ((h14.down h16).call (h16.here))).call h24)).and h46
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam (h9.lam (h13.any h47))))))
  decide

theorem Built.sim_Alphabet_run : Built (@TreeColors.Alphabet.run) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h16 := ((h3.here).down h5).down h7
    let h17 := ((Built.sim_Alphabet_Counter.localize h7.plus).call ((((h1.here).down h3).down h5).down h7)).call h16
    let h23 := h5.lam (h7.lam ((Built.peak.localize h7.plus).call ((h17.call ((h5.here).down h7)).call (h7.here))))
    exact Live.close (h1.lam (h3.lam h23))
  decide

theorem Built.sim_eighteenthEntry : Built (@TreeColors.eighteenthEntry) (1000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventeenthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close (((((Built.sim_Alphabet_run.localize (fun _ : Unit => digit 0)).call h2).call h2).call h2).call h2)
  decide

theorem victory18 : 2^TreeColors.eighteenthEntry < capacitor :=
  affordable Built.sim_eighteenthEntry (q:=132) (by decide) (by decide)

end
end Kinetic
