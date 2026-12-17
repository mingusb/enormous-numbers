import KineticIncidence

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Dice_point : Built (@TreeColors.Dice.point) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := ((Built.power.localize h1.plus).call (Live.nat 2 h1.plus)).call (h1.here)
    exact Live.close (h1.lam ((Built.sim_Int_ofNat.localize h1.plus).call h7))
  decide

theorem Built.sim_Dice_moment : Built (@TreeColors.Dice.moment) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (Area.int.localize (fun _ : Unit => digit 0))
    let h5 := h3.arr (h1.arr h3)
    let h9 := (Area.nat.localize h5.plus).arr (Area.int.localize h5.plus)
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h14 := ((h5.here).down h9).down h11
    let h15 := (h9.here).down h11
    let h18 := Live.nat 0 h11.plus
    let h23 := h11.every ((((h14.call h15).call h12).call h18).is ((Built.sim_Int_ofNat.localize h11.plus).call h18))
    let h25 := Area.nat.localize h11.plus
    let h26 := h25.here
    let h28 := h15.down h25
    let h30 := h12.down h25
    let h31 := ((h14.down h25).call h28).call h30
    let h44 := ((Built.int_power.localize h25.plus).call ((Built.sim_Dice_point.localize h25.plus).call h26)).call h30
    let h45 := ((Built.int_mul.localize h25.plus).call (h28.call h26)).call h44
    let h48 := h25.every ((h31.call (h26.succ)).is (((Built.int_add.localize h25.plus).call (h31.call h26)).call h45))
    refine Live.close (Live.solve (h5.lam ((h9.every h23).and (h9.every (h11.every h48)))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 m
      induction m with
      | zero => rw [TreeColors.Dice.moment.eq_1,t0];rfl
      | succ m ih => rw [TreeColors.Dice.moment.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Dice.moment.eq_1,@TreeColors.Dice.moment.eq_2⟩
  decide

theorem Built.sim_Dice_faces : Built (@TreeColors.Dice.faces) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (h1.arr (Area.int.localize (fun _ : Unit => digit 0))).arr (h1.arr h1)
    let h9 := (Area.nat.localize h5.plus).arr (Area.int.localize h5.plus)
    let h10 := h9.here
    let h11 := (h5.here).down h9
    let h13 := Live.nat 0 h9.plus
    let h17 := Area.nat.localize h9.plus
    let h18 := h17.here
    let h20 := h10.down h17
    let h21 := (h11.down h17).call h20
    let h29 := (Built.int_abs.localize h17.plus).call (h20.call h18)
    let h32 := h17.every ((h21.call (h18.succ)).is (((Built.add.localize h17.plus).call (h21.call h18)).call h29))
    refine Live.close (Live.solve (h5.lam ((h9.every (((h11.call h10).call h13).is h13)).and (h9.every h32))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Dice.faces.eq_1,t0]
      | succ m ih => rw [TreeColors.Dice.faces.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Dice.faces.eq_1,@TreeColors.Dice.faces.eq_2⟩
  decide

theorem Built.sim_Dice_equal : Built (@TreeColors.Dice.equal) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Area.nat.localize h1.plus).arr (Area.int.localize h1.plus)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h12 := ((h1.here).down h5).down h7
    let h21 := ((Built.add.localize h7.plus).call h12).call (Live.nat 2 h7.plus)
    let h25 := (Built.sim_Int_ofNat.localize h7.plus).call (Live.nat 0 h7.plus)
    let h26 := ((((Built.sim_Dice_moment.localize h7.plus).call ((h5.here).down h7)).call h8).call h21).is h25
    exact Live.close (h1.lam (h5.lam (h7.every ((((Built.upto.localize h7.plus).call h8).call h12).imp h26))))
  decide

theorem Built.sim_Dice_possible : Built (@TreeColors.Dice.possible) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h7 := (Area.nat.localize h3.plus).arr (Area.int.localize h3.plus)
    let h8 := h7.here
    let h11 := ((h1.here).down h3).down h7
    let h17 := (h3.here).down h7
    let h23 := Live.nat 2 h7.plus
    let h24 := ((Built.add.localize h7.plus).call h11).call h23
    let h28 := ((Built.mul.localize h7.plus).call h23).call h17
    let h29 := (((Built.sim_Dice_faces.localize h7.plus).call h8).call h24).is h28
    let h30 := (((Built.less.localize h7.plus).call (Live.nat 0 h7.plus)).call h17).and h29
    exact Live.close (h1.lam (h3.lam (h7.any ((((Built.sim_Dice_equal.localize h7.plus).call h11).call h8).and h30))))
  decide

theorem Built.sim_Dice_least : Built (@TreeColors.Dice.least) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := h1.lam ((Built.mini.localize h1.plus).call ((Built.sim_Dice_possible.localize h1.plus).call (h1.here)))
    exact Live.close h7
  decide

theorem Built.sim_Dice_cost : Built (@TreeColors.Dice.cost) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Built.sim_Dice_least.localize h1.plus).call ((Built.sim_Suite_horizon.localize h1.plus).call (h1.here))
    exact Live.close (h1.lam h6)
  decide

theorem Built.sim_Lamps_clock : Built (@TreeColors.Lamps.clock) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h8 := h7.here
    let h13 := h7.lam (((Built.add.localize h7.plus).call h8).call (Live.nat 1 h7.plus))
    let h15 := h4.down h7
    let h18 := Area.nat.localize h7.plus
    let h20 := Area.nat.localize h18.plus
    let h29 := (((h15.down h18).down h20).call ((h8.down h18).down h20)).call (h20.here)
    let h33 := h20.lam (((Built.add.localize h20.plus).call h29).call (Live.nat 1 h20.plus))
    let h38 := h18.lam ((((Live.sim_repeatOp h20).call h33).call (h18.here)).call (Live.nat 1 h18.plus))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is h13).and (h7.every ((h15.call (h8.succ)).is h38)))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Lamps.clock.eq_1,t0]
      | succ m ih => rw [TreeColors.Lamps.clock.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Lamps.clock.eq_1,@TreeColors.Lamps.clock.eq_2⟩
  decide

theorem Built.sim_Lamps_expense : Built (@TreeColors.Lamps.expense) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h10 := (h1.here).succ
    let h11 := (Built.sim_Lamps_clock.localize h1.plus).call h10
    let h15 := (((Live.sim_repeatOp (Area.nat.localize h1.plus)).call h11).call h10).call (Live.nat 0 h1.plus)
    let h17 := (Built.add.localize h1.plus).call (((Built.mul.localize h1.plus).call (Live.nat 2 h1.plus)).call h15)
    refine Live.close (Live.congr (h1.lam (h17.call (Live.nat 1 h1.plus))) ?_)
    intro _;funext j;exact (TreeColors.Lamps.sharp j).symm
  decide

theorem Built.sim_PrefixOrder_ones : Built (@TreeColors.PrefixOrder.ones) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (h1.arr (Area.bool.localize (fun _ : Unit => digit 0))).arr (h1.arr h1)
    let h9 := (Area.nat.localize h5.plus).arr (Area.bool.localize h5.plus)
    let h10 := h9.here
    let h11 := (h5.here).down h9
    let h13 := Live.nat 0 h9.plus
    let h17 := Area.nat.localize h9.plus
    let h18 := h17.here
    let h20 := h10.down h17
    let h21 := (h11.down h17).call h20
    let h29 := (Built.toNat.localize h17.plus).call (h20.call h18)
    let h32 := h17.every ((h21.call (h18.succ)).is (((Built.add.localize h17.plus).call (h21.call h18)).call h29))
    refine Live.close (Live.solve (h5.lam ((h9.every (((h11.call h10).call h13).is h13)).and (h9.every h32))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.PrefixOrder.ones.eq_1,t0]
      | succ m ih => rw [TreeColors.PrefixOrder.ones.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.PrefixOrder.ones.eq_1,@TreeColors.PrefixOrder.ones.eq_2⟩
  decide

theorem Built.sim_PrefixOrder_move : Built (@TreeColors.PrefixOrder.move) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h7 := (Area.nat.localize h3.plus).arr (Area.bool.localize h3.plus)
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h13 := Built.sim_Machine_Eval.localize h11.plus
    let h17 := (((h3.here).down h7).down h9).down h11
    let h21 := (Built.sim_Scan_Box_e.localize h11.plus).call h17
    let h26 := ((((h1.here).down h3).down h7).down h9).down h11
    let h28 := Live.nat 0 h11.plus
    let h29 := (((h13.call ((Built.sim_Scan_Box_p.localize h11.plus).call h17)).call h21).call h26).call h28
    let h36 := (Built.sim_Scan_Box_d.localize h11.plus).call h17
    let h40 := h10.down h11
    let h43 := ((Built.add.localize h11.plus).call h40).call (Live.nat 1 h11.plus)
    let h44 := (((h13.call ((Built.sim_Scan_Box_q.localize h11.plus).call h17)).call h36).call h12).call h43
    let h46 := (h7.here).down h9
    let h51 := (h44.call (((Built.sim_PrefixOrder_ones.localize h11.plus).call (h46.down h11)).call h40)).call h28
    let h55 := h46.call h10
    let h57 := (h11.any (((h29.call h28).call h12).and h51)).ite ((Built.inverse.localize h9.plus).call h55) h55
    exact Live.close (h1.lam (h3.lam (h7.lam (h9.lam h57))))
  decide

theorem Built.sim_PrefixOrder_fixes : Built (@TreeColors.PrefixOrder.fixes) (1000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.bool.localize (fun _ : Unit => digit 0))
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h10 := (Area.nat.localize h6.plus).arr (Area.bool.localize h6.plus)
    let h11 := h10.here
    let h17 := ((h4.here).down h6).down h10
    let h18 := (Live.sim_repeatOp ((Area.nat.localize h10.plus).arr (Area.bool.localize h10.plus))).call h17
    exact Live.close (h4.lam (h6.lam (h10.every (((h18.call ((h6.here).down h10)).call h11).is h11))))
  decide

theorem Built.sim_PrefixOrder_order : Built (@TreeColors.PrefixOrder.order) (10000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.bool.localize (fun _ : Unit => digit 0))
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h13 := (h4.here).down h6
    let h16 := Area.nat.localize h6.plus
    let h17 := h16.here
    let h29 := ((Built.upto.localize h16.plus).call (h7.down h16)).call h17
    let h30 := (((Built.sim_PrefixOrder_fixes.localize h16.plus).call (h13.down h16)).call h17).imp h29
    let h32 := h16.every ((((Built.less.localize h16.plus).call (Live.nat 0 h16.plus)).call h17).imp h30)
    let h33 := (((Built.sim_PrefixOrder_fixes.localize h6.plus).call h13).call h7).and h32
    exact Live.close (h4.lam (h6.lam ((((Built.less.localize h6.plus).call (Live.nat 0 h6.plus)).call h7).and h33)))
  decide

theorem Built.sim_PrefixOrder_candidate : Built (@TreeColors.PrefixOrder.candidate) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.sim_Scan_Box.localize h3.plus
    let h6 := h5.here
    let h9 := ((h1.here).down h3).down h5
    let h15 := ((Built.sim_PrefixOrder_move.localize h5.plus).call h9).call h6
    let h18 := ((Built.sim_PrefixOrder_order.localize h5.plus).call h15).call ((h3.here).down h5)
    exact Live.close (h1.lam (h3.lam (h5.any ((((Built.sim_Scan_Size.localize h5.plus).call h9).call h6).and h18))))
  decide

theorem Built.sim_PrefixOrder_largest : Built (@TreeColors.PrefixOrder.largest) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Built.peak.localize h1.plus).call ((Built.sim_PrefixOrder_candidate.localize h1.plus).call (h1.here))
    exact Live.close (h1.lam h6)
  decide

theorem Built.sim_Boundary_needed : Built (@TreeColors.Boundary.needed) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    refine Live.close (Live.congr (h1.lam (((Built.power.localize h1.plus).call (Live.nat 2 h1.plus)).call (h1.here))) ?_)
    intro _;funext j;exact (TreeColors.Boundary.sharp j).symm
  decide

theorem Built.sim_Boundary_cost : Built (@TreeColors.Boundary.cost) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Built.sim_Beacons_start.localize h1.plus).call (h1.here)
    exact Live.close (h1.lam ((Built.sim_Boundary_needed.localize h1.plus).call h5))
  decide

theorem Built.sim_Signals_lamp : Built (@TreeColors.Signals.lamp) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Scan_Box.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h12 := Built.sim_Machine_Eval.localize h10.plus
    let h15 := ((h6.here).down h8).down h10
    let h19 := (Built.sim_Scan_Box_e.localize h10.plus).call h15
    let h23 := (((h4.here).down h6).down h8).down h10
    let h25 := (h8.here).down h10
    let h26 := (((h12.call ((Built.sim_Scan_Box_p.localize h10.plus).call h15)).call h19).call h23).call h25
    let h27 := Live.nat 0 h10.plus
    let h34 := (Built.sim_Scan_Box_d.localize h10.plus).call h15
    let h40 := (((((h2.here).down h4).down h6).down h8).down h10).call h11
    let h42 := (((h12.call ((Built.sim_Scan_Box_q.localize h10.plus).call h15)).call h34).call h40).call h25
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.lam (h10.any (((h26.call h27).call h11).and ((h42.call h23).call h27)))))))
  decide

theorem Built.sim_Signals_changes : Built (@TreeColors.Signals.changes) (100000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.prop.localize (fun _ : Unit => digit 0))
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h7 := (h3.here).down h5
    let h15 := ((h7.call h6).is (h7.call (((Built.add.localize h5.plus).call h6).call (Live.nat 1 h5.plus)))).neg
    exact Live.close (h3.lam (h5.lam h15))
  decide

theorem Built.sim_Signals_final : Built (@TreeColors.Signals.final) (1000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.prop.localize (fun _ : Unit => digit 0))
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h17 := ((h3.here).down h5).down h7
    let h20 := Area.nat.localize h7.plus
    let h21 := h20.here
    let h30 := (((Built.sim_Signals_changes.localize h20.plus).call (h17.down h20)).call h21).neg
    let h32 := h20.every ((((Built.less.localize h20.plus).call (h8.down h20)).call h21).imp h30)
    let h33 := (((Built.sim_Signals_changes.localize h7.plus).call h17).call h8).and h32
    let h34 := (((h5.here).down h7).is (((Built.add.localize h7.plus).call h8).call (Live.nat 1 h7.plus))).and h33
    exact Live.close (h3.lam (h5.lam (h7.any h34)))
  decide

theorem Built.sim_Signals_outputs : Built (@TreeColors.Signals.outputs) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Scan_Box.localize h6.plus
    let h9 := h8.here
    let h12 := ((h4.here).down h6).down h8
    let h21 := ((Built.sim_Signals_lamp.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h12
    let h25 := ((Built.sim_Signals_final.localize h8.plus).call (h21.call h9)).call ((h6.here).down h8)
    let h30 := h2.lam (h4.lam (h6.lam (h8.any ((((Built.sim_Scan_Size.localize h8.plus).call h12).call h9).and h25))))
    exact Live.close h30
  decide

theorem Built.sim_Signals_latest : Built (@TreeColors.Signals.latest) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Signals_outputs.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.peak.localize h4.plus).call h10)))
  decide

theorem Built.sim_Signals_tier : Built (@TreeColors.Signals.tier) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h8 := h7.here
    let h11 := h4.down h7
    let h18 := h7.every ((h11.call (h8.succ)).is ((Built.sim_Signals_latest.localize h7.plus).call (h11.call h8)))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is (h7.lam h8)).and h18)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Signals.tier.eq_1,t0];rfl
      | succ m ih => rw [TreeColors.Signals.tier.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Signals.tier.eq_1,@TreeColors.Signals.tier.eq_2⟩
  decide

theorem Built.sim_Signals_time : Built (@TreeColors.Signals.time) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h7 := ((Built.add.localize h1.plus).call h2).call (Live.nat 1 h1.plus)
    exact Live.close (h1.lam (((Built.sim_Signals_tier.localize h1.plus).call h7).call h2))
  decide

theorem Built.sim_Pairs_least : Built (@TreeColors.Pairs.least) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Built.power.localize h1.plus
    refine Live.close (Live.congr (h1.lam ((h3.call (Live.nat 3 h1.plus)).call ((h3.call (Live.nat 2 h1.plus)).call (h1.here)))) ?_)
    intro _;funext j;exact (TreeColors.Pairs.sharp j).symm
  decide

theorem Built.sim_Pairs_amount : Built (@TreeColors.Pairs.amount) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Built.sim_Pairs_least.localize h1.plus).call ((Built.sim_Signals_time.localize h1.plus).call (h1.here))
    exact Live.close (h1.lam h6)
  decide

theorem Built.sim_sixtyFirstEntry : Built (@TreeColors.sixtyFirstEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixtiethEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Dice_cost.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_sixtySecondEntry : Built (@TreeColors.sixtySecondEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixtyFirstEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Lamps_expense.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_sixtyThirdEntry : Built (@TreeColors.sixtyThirdEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixtySecondEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_PrefixOrder_largest.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_sixtyFourthEntry : Built (@TreeColors.sixtyFourthEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixtyThirdEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Boundary_cost.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_sixtyFifthEntry : Built (@TreeColors.sixtyFifthEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixtyFourthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Signals_time.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_sixtySixthEntry : Built (@TreeColors.sixtySixthEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixtyFifthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Pairs_amount.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 648 in
theorem victory66 : 2^TreeColors.sixtySixthEntry < capacitor :=
  affordable Built.sim_sixtySixthEntry (q:=324) (by decide) (by decide)

end
end Kinetic
