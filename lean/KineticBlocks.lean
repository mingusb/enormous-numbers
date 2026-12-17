import KineticTableLaws

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Blocks_plus : Built (@TreeColors.Blocks.plus) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Built.add.localize h3.plus
    exact Live.close (h1.lam (h3.lam ((h5.call ((h5.call ((h1.here).down h3)).call (h3.here))).call (Live.nat 1 h3.plus))))
  decide

theorem Built.sim_Blocks_Packet : Built (@TreeColors.Blocks.Packet) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h9 := (Area.nat.localize h6.plus).list
    let h11 := Area.nat.localize h9.plus
    let h15 := h11.arr ((h11.list).arr (Area.prop.localize h9.plus))
    let h16 := h15.here
    let h17 := Area.nat.localize h15.plus
    let h18 := h17.here
    let h19 := h16.down h17
    let h21 := Area.nat.localize h17.plus
    let h25 := h21.here
    let h26 := Area.nat.localize h21.plus
    let h27 := h26.list
    let h28 := h27.here
    let h30 := h18.down h21
    let h31 := h30.down h27
    let h33 := h25.down h27
    let h41 := (((((h4.here).down h6).down h9).down h15).down h17).down h21
    let h44 := h19.down h21
    let h45 := h44.down h27
    let h60 := ((((((h2.here).down h4).down h6).down h9).down h15).down h17).down h21
    let h64 := ((Live.cons (Area.nat.localize h27.plus)).call ((h60.down h27).call h33)).call h28
    let h65 := (h45.call h31).call h64
    let h66 := ((h45.call (((Built.add.localize h27.plus).call h33).call (Live.nat 1 h27.plus))).call h28).imp h65
    let h67 := (((Built.less.localize h27.plus).call h33).call (h41.down h27)).imp h66
    let h71 := h17.every (h21.every (h27.every ((((Built.upto.localize h27.plus).call h31).call h33).imp h67)))
    let h74 := (Area.nat.localize h26.plus).list
    let h75 := h74.here
    let h78 := (h30.down h26).down h74
    let h81 := (h25.down h26).down h74
    let h89 := (h44.down h26).down h74
    let h96 := Live.cons (Area.nat.localize h74.plus)
    let h97 := (h26.here).down h74
    let h99 := (h96.call h97).call h75
    let h107 := ((Built.sim_Blocks_plus.localize h74.plus).call (((h60.down h26).down h74).call h81)).call h97
    let h110 := (h89.call h78).call ((h96.call h107).call h75)
    let h111 := ((h89.call (((Built.add.localize h74.plus).call h81).call (Live.nat 1 h74.plus))).call h99).imp h110
    let h112 := (((Built.less.localize h74.plus).call h81).call ((h41.down h26).down h74)).imp h111
    let h116 := h21.every (h26.every (h74.every ((((Built.upto.localize h74.plus).call h78).call h81).imp h112)))
    let h124 := h71.imp ((h17.every h116).imp ((h16.call (((h6.here).down h9).down h15)).call ((h9.here).down h15)))
    let h129 := h4.lam (h6.lam (h9.lam (h15.every ((h17.every ((h19.call h18).call (Live.nil h21))).imp h124))))
    refine Live.close (Live.congr (h2.lam h129) ?_)
    intro _
    funext b0 b1 b2 b3
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Blocks.Packet b0 b1) (@TreeColors.Blocks.Packet.done b0 b1)
        (@TreeColors.Blocks.Packet.fresh b0 b1) (@TreeColors.Blocks.Packet.merge b0 b1)
    intro m r h0 h1 h2
    induction m with
    | @done x0 => exact h0 x0
    | @fresh x0 x1 x2 x3 x4 _x5 ih0 => exact h1 x0 x1 x2 x3 x4 ih0
    | @merge x0 x1 x2 x3 x4 x5 _x6 ih0 => exact h2 x0 x1 x2 x3 x4 x5 ih0
  decide

theorem Built.sim_Blocks_cost : Built (@TreeColors.Blocks.cost) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h7 := h6.here
    let h8 := (h3.here).down h6
    let h10 := Live.nat 0 h6.plus
    let h14 := Area.nat.localize h6.plus
    let h15 := h14.here
    let h17 := h7.down h14
    let h18 := (h8.down h14).call h17
    let h21 := Built.add.localize h14.plus
    let h28 := (h21.call ((h21.call (h18.call h15)).call (h17.call h15))).call (Live.nat 1 h14.plus)
    let h32 := (h6.every (((h8.call h7).call h10).is h10)).and (h6.every (h14.every ((h18.call (h15.succ)).is h28)))
    refine Live.close (Live.solve (h3.lam h32) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Blocks.cost.eq_1,t0]
      | succ m ih => rw [TreeColors.Blocks.cost.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Blocks.cost.eq_1,@TreeColors.Blocks.cost.eq_2⟩
  decide

theorem Built.sim_Blocks_Large : Built (@TreeColors.Blocks.Large) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.list).arr h7
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.arr h11
    let h13 := h12.here
    let h23 := ((((h1.here).down h3).down h5).down h9).down h12
    let h27 := (((h3.here).down h5).down h9).down h12
    let h29 := (((Built.sim_Ramsey_demand.localize h12.plus).call h23).call h27).call h13
    let h31 := (Built.upto.localize h12.plus).call (((Built.sim_Blocks_cost.localize h12.plus).call h13).call h29)
    let h35 := Area.nat.localize h12.plus
    let h38 := (Area.nat.localize h35.plus).list
    let h39 := h38.here
    let h42 := (h13.down h35).down h38
    let h49 := (h27.down h35).down h38
    let h51 := (((Built.sim_Ramsey_demand.localize h38.plus).call ((h23.down h35).down h38)).call h49).call h42
    let h55 := ((((Built.sim_Blocks_Packet.localize h38.plus).call h42).call h51).call (Live.nat 0 h38.plus)).call h39
    let h65 := (((((h9.here).down h12).down h35).down h38).call h39).is ((h35.here).down h38)
    let h69 := h35.any (h38.every (h55.imp ((((Live.length (Area.nat.localize h38.plus)).call h39).is h49).imp h65)))
    let h70 := (h31.call (((h5.here).down h9).down h12)).and h69
    let h75 := h3.lam (h5.lam (h9.lam (h12.any (((Built.sim_Increases.localize h12.plus).call h13).and h70))))
    exact Live.close (h1.lam h75)
  decide

theorem Built.sim_Blocks_Counter : Built (@TreeColors.Blocks.Counter) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := (h9.list).arr h9
    let h12 := h11.here
    let h14 := (Area.nat.localize h11.plus).list
    let h22 := (((h5.here).down h7).down h11).down h14
    let h30 := (Built.sim_Blocks_Large.localize h11.plus).call (((((h1.here).down h3).down h5).down h7).down h11)
    let h38 := (((h30.call ((((h3.here).down h5).down h7).down h11)).call ((h7.here).down h11)).call h12).neg
    let h39 := (h14.every (((Built.less.localize h14.plus).call ((h12.down h14).call (h14.here))).call h22)).and h38
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam (h11.any h39)))))
  decide

theorem Built.sim_Blocks_run : Built (@TreeColors.Blocks.run) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h12 := (h3.here).down h5
    let h13 := ((Built.sim_Blocks_Counter.localize h5.plus).call (((h1.here).down h3).down h5)).call h12
    exact Live.close (h1.lam (h3.lam (h5.lam ((Built.peak.localize h5.plus).call (h13.call (h5.here))))))
  decide

theorem Built.sim_Duet_Fits : Built (@TreeColors.Duet.Fits) (10000000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h3 := h2.prod h2
    let h6 := (Area.nat.localize h3.plus).list
    let h9 := (Area.nat.localize h6.plus).list
    let h12 := (Area.nat.localize h9.plus).list
    let h13 := h12.here
    let h16 := Area.nat.localize h12.plus
    let h17 := Live.append h16
    let h18 := h16.list
    let h22 := (((h3.here).down h6).down h9).down h12
    let h32 := ((h9.here).down h12).is ((h17.call ((Live.snd h18 h18).call h22)).call h13)
    let h33 := ((((h6.here).down h9).down h12).is ((h17.call ((Live.fst h18 h18).call h22)).call h13)).and h32
    exact Live.close (h3.lam (h6.lam (h9.lam (h12.any h33))))
  decide

theorem Built.sim_Duet_Move : Built (@TreeColors.Duet.Move) (100000000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h3 := h2.prod h2
    let h5 := (h3.prod h3).list
    let h8 := (Area.nat.localize h5.plus).list
    let h9 := h8.prod h8
    let h12 := (Area.nat.localize h9.plus).list
    let h13 := h12.prod h12
    let h16 := (Area.nat.localize h13.plus).list
    let h17 := h16.prod h16
    let h18 := h17.prod h17
    let h19 := h18.here
    let h21 := (Area.nat.localize h18.plus).list
    let h22 := h21.prod h21
    let h30 := Built.sim_Duet_Fits.localize h18.plus
    let h34 := Live.fst h21 h21
    let h36 := ((h9.here).down h13).down h18
    let h39 := (h13.here).down h18
    let h45 := Live.snd h21 h21
    let h49 := ((h30.call ((Live.snd h22 h22).call h19)).call (h45.call h36)).call (h45.call h39)
    let h50 := (((h30.call ((Live.fst h22 h22).call h19)).call (h34.call h36)).call (h34.call h39)).and h49
    let h52 := h18.any ((((Live.mem (h22.prod h22)).call ((((h5.here).down h9).down h13).down h18)).call h19).and h50)
    exact Live.close (h5.lam (h9.lam (h13.lam h52)))
  decide

theorem Built.sim_Duet_small : Built (@TreeColors.Duet.small) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h5 := h4.here
    let h7 := Area.nat.localize h4.plus
    let h12 := (h1.here).down h4
    let h15 := ((Built.add.localize h4.plus).call h12).call (Live.nat 1 h4.plus)
    let h17 := h7.here
    let h26 := ((Built.upto.localize h7.plus).call h17).call (h12.down h7)
    let h28 := h7.every ((((Live.mem (Area.nat.localize h7.plus)).call (h5.down h7)).call h17).imp h26)
    exact Live.close (h1.lam (h4.lam ((((Built.upto.localize h4.plus).call ((Live.length h7).call h5)).call h15).and h28)))
  decide

theorem Built.sim_Duet_Small : Built (@TreeColors.Duet.Small) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h5 := h4.prod h4
    let h8 := h5.prod ((h5.prod h5).list)
    let h9 := h8.here
    let h11 := (h1.here).down h8
    let h12 := (Built.sim_Duet_small.localize h8.plus).call h11
    let h14 := (Area.nat.localize h8.plus).list
    let h16 := h14.prod h14
    let h17 := h16.prod h16
    let h18 := h17.list
    let h20 := (Live.fst h16 h18).call h9
    let h37 := (Built.add.localize h8.plus).call (((Built.mul.localize h8.plus).call (Live.nat 2 h8.plus)).call h11)
    let h39 := h37.call (Live.nat 1 h8.plus)
    let h40 := ((Built.upto.localize h8.plus).call ((Live.length h17).call ((Live.snd h16 h18).call h9))).call h39
    let h41 := h17.here
    let h43 := (Area.nat.localize h17.plus).list
    let h44 := h43.prod h43
    let h45 := h44.prod h44
    let h55 := (Built.sim_Duet_small.localize h17.plus).call (h11.down h17)
    let h56 := Live.fst h43 h43
    let h58 := (Live.fst h44 h44).call h41
    let h61 := Live.snd h43 h43
    let h65 := (Live.snd h44 h44).call h41
    let h71 := (h55.call (h61.call h58)).and ((h55.call (h56.call h65)).and (h55.call (h61.call h65)))
    let h72 := (h55.call (h56.call h58)).and h71
    let h74 := h17.every ((((Live.mem h45).call ((Live.snd h44 (h45.list)).call (h9.down h17))).call h41).imp h72)
    let h76 := (h12.call ((Live.snd h14 h14).call h20)).and (h40.and h74)
    exact Live.close (h1.lam (h8.lam ((h12.call ((Live.fst h14 h14).call h20)).and h76)))
  decide

theorem Built.sim_Duet_Clears : Built (@TreeColors.Duet.Clears) (100000000000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h3 := h2.prod h2
    let h6 := h3.prod ((h3.prod h3).list)
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.list
    let h12 := h11.prod h11
    let h16 := (h12.prod h12).list
    let h18 := (h6.here).down h8
    let h20 := (Built.sim_Duet_Move.localize h8.plus).call ((Live.snd h12 h16).call h18)
    let h27 := Live.nil h10
    let h29 := ((Live.paired h11 h11).call h27).call h27
    let h30 := ((((Live.sim_Rewrite_Path h12).call h20).call (h8.here)).call ((Live.fst h12 h16).call h18)).call h29
    exact Live.close (h6.lam (h8.lam h30))
  decide

theorem Built.sim_Duet_First : Built (@TreeColors.Duet.First) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h5 := h4.prod h4
    let h8 := h5.prod ((h5.prod h5).list)
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h16 := (h8.here).down h10
    let h21 := Area.nat.localize h10.plus
    let h22 := h21.here
    let h30 := ((Built.upto.localize h21.plus).call (h11.down h21)).call h22
    let h32 := h21.every ((((Built.sim_Duet_Clears.localize h21.plus).call (h16.down h21)).call h22).imp h30)
    let h33 := (((Built.sim_Duet_Clears.localize h10.plus).call h16).call h11).and h32
    let h34 := (((Built.sim_Duet_Small.localize h10.plus).call (((h1.here).down h8).down h10)).call h16).and h33
    exact Live.close (h1.lam (h8.lam (h10.lam h34)))
  decide

theorem Built.sim_Duet_longest : Built (@TreeColors.Duet.longest) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h7 := (Area.nat.localize h4.plus).list
    let h8 := h7.prod h7
    let h11 := h8.prod ((h8.prod h8).list)
    let h17 := ((Built.sim_Duet_First.localize h11.plus).call (((h1.here).down h4).down h11)).call (h11.here)
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam (h11.any (h17.call ((h4.here).down h11))))))
  decide

end
end Kinetic
