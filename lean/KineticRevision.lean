import KineticListOrder

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Reset_plus : Built (@TreeColors.Reset.plus) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := (h2.bounded).arr (Area.nat.localize h1.plus)
    let h7 := h2.down h5
    let h10 := (h7.bounded).arr (Area.nat.localize h5.plus)
    let h13 := (h7.down h10).bounded
    let h14 := h13.here
    let h21 := ((h10.here).down h13).call h14
    let h23 := h13.lam (((Built.add.localize h13.plus).call ((((h5.here).down h10).down h13).call h14)).call h21)
    exact Live.close (h1.lam (h5.lam (h10.lam h23)))
  decide

theorem Built.sim_Reset_empty : Built (@TreeColors.Reset.empty) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (h1.here).bounded
    let h4 := h3.here
    exact Live.close (h1.lam (h3.lam (Live.nat 0 h3.plus)))
  decide

theorem Built.sim_Reset_sumOf : Built (@TreeColors.Reset.sumOf) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := ((h1.here).bounded).arr (Area.nat.localize h1.plus)
    let h8 := h1.pi ((h5.list).arr h5)
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h12 := (h8.here).down h10
    let h16 := (h11.bounded).arr (Area.nat.localize h10.plus)
    let h21 := ((h12.call h11).call (Live.nil h16)).is ((Built.sim_Reset_empty.localize h10.plus).call h11)
    let h24 := h11.down h16
    let h28 := ((h24.bounded).arr (Area.nat.localize h16.plus)).list
    let h29 := h28.here
    let h32 := h24.down h28
    let h33 := ((h12.down h16).down h28).call h32
    let h38 := (h16.here).down h28
    let h46 := (((Built.sim_Reset_plus.localize h28.plus).call h32).call h38).call (h33.call h29)
    let h47 := (h33.call (((Live.cons ((h32.bounded).arr (Area.nat.localize h28.plus))).call h38).call h29)).is h46
    refine Live.close (Live.solve (h8.lam ((h10.every h21).and (h10.every (h16.every (h28.every h47))))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext d l
      induction l with
      | nil => exact (b d).symm
      | cons x l ih => rw [TreeColors.Reset.sumOf,t,ih]
    rintro rfl
    exact ⟨@TreeColors.Reset.sumOf.eq_1,@TreeColors.Reset.sumOf.eq_2⟩
  decide

theorem Built.sim_Reset_back : Built (@TreeColors.Reset.back) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h1.here).down h3
    let h8 := (h5.bounded).arr (Area.nat.localize h3.plus)
    let h11 := (h5.down h8).bounded
    let h19 := ((Built.power.localize h11.plus).call (Live.nat 2 h11.plus)).call (((h3.here).down h8).down h11)
    let h24 := h11.every (((Built.dvd.localize h11.plus).call h19).call (((h8.here).down h11).call (h11.here)))
    exact Live.close (h1.lam (h3.lam (h8.lam h24)))
  decide

theorem Built.sim_Reset_free : Built (@TreeColors.Reset.free) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h1.here).down h3
    let h9 := ((h5.bounded).arr (Area.nat.localize h3.plus)).list
    let h11 := h5.down h9
    let h15 := ((h11.bounded).arr (Area.nat.localize h9.plus)).list
    let h16 := h15.here
    let h17 := h11.down h15
    let h20 := (h17.bounded).arr (Area.nat.localize h15.plus)
    let h35 := ((Built.sim_Reset_sumOf.localize h15.plus).call h17).call h16
    let h36 := (((Built.sim_Reset_back.localize h15.plus).call h17).call (((h3.here).down h9).down h15)).call h35
    let h38 := ((h16.is (Live.nil h20)).neg).imp (h36.neg)
    let h41 := h9.lam (h15.every ((((Live.sim_List_Sublist h20).call h16).call ((h9.here).down h15)).imp h38))
    exact Live.close (h1.lam (h3.lam h41))
  decide

theorem Built.sim_Reset_read : Built (@TreeColors.Reset.read) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (h1.arr (h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h16 := (((h6.here).down h8).down h10).down h12
    let h18 := ((h8.here).down h10).down h12
    let h22 := (h10.here).down h12
    let h29 := h13.is (((Built.add.localize h12.plus).call h22).call (Live.nat 1 h12.plus))
    let h32 := h10.every (h12.every (((((h16.call h18).call (Live.nat 0 h12.plus)).call h22).call h13).is h29))
    let h34 := Area.nat.localize h12.plus
    let h35 := h34.here
    let h36 := h16.down h34
    let h37 := h18.down h34
    let h41 := h22.down h34
    let h43 := h13.down h34
    let h48 := ((h37.bounded).arr (Area.nat.localize h34.plus)).list
    let h50 := h37.down h48
    let h53 := (h50.bounded).arr (Area.nat.localize h48.plus)
    let h56 := h50.down h53
    let h59 := (h41.down h48).down h53
    let h60 := ((Built.sim_Reset_free.localize h53.plus).call h56).call h59
    let h61 := (h48.here).down h53
    let h64 := Area.nat.localize h53.plus
    let h65 := (h56.bounded).arr h64
    let h73 := Area.nat.localize h64.plus
    let h85 := (((h35.down h48).down h53).down h64).down h73
    let h91 := ((Built.add.localize h73.plus).call ((h64.here).down h73)).call (Live.nat 1 h73.plus)
    let h92 := ((((((h36.down h48).down h53).down h64).down h73).call ((h56.down h64).down h73)).call h85).call h91
    let h102 := ((Built.add.localize h53.plus).call ((Live.length h65).call h61)).call (Live.nat 1 h53.plus)
    let h104 := (((Live.sim_Rewrite_Path h64).call (h64.lam (h73.lam (h92.call (h73.here))))).call h102).call h59
    let h107 := h104.call ((h43.down h48).down h53)
    let h110 := h53.any ((h60.call h61).and (((h60.call (((Live.cons h65).call (h53.here)).call h61)).neg).and h107))
    let h114 := h12.every (h34.every (((((h36.call h37).call (h35.succ)).call h41).call h43).is (h48.any h110)))
    refine Live.close (Live.solve (h6.lam ((h8.every h32).and (h8.every (h10.every h114)))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m a2 a3
      induction m generalizing a2 a3 with
      | zero => rw [TreeColors.Reset.read.eq_1,t0]
      | succ m ih => rw [TreeColors.Reset.read.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Reset.read.eq_1,@TreeColors.Reset.read.eq_2⟩
  decide

theorem Built.sim_Reset_last : Built (@TreeColors.Reset.last) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h8 := (Built.peak.localize h1.plus).call ((((Built.sim_Reset_read.localize h1.plus).call h2).call h2).call h2)
    exact Live.close (h1.lam h8)
  decide

theorem Built.sim_Chorus_fits : Built (@TreeColors.Chorus.fits) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h10 := Built.less.localize h8.plus
    let h21 := (h10.call (((h6.here).down h8).call h9)).call (((h3.here).down h6).down h8)
    let h25 := h3.lam (h6.lam (h8.every (((h10.call h9).call ((((h1.here).down h3).down h6).down h8)).imp h21)))
    exact Live.close (h1.lam h25)
  decide

theorem Built.sim_Chorus_beat : Built (@TreeColors.Chorus.beat) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (h1.arr (h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.arr h14
    let h17 := Area.nat.localize h15.plus
    let h18 := h17.arr h17
    let h19 := h18.here
    let h24 := ((((h8.here).down h10).down h12).down h15).down h18
    let h29 := ((Built.sim_Chorus_fits.localize h18.plus).call h24).call ((((h10.here).down h12).down h15).down h18)
    let h30 := (h15.here).down h18
    let h33 := Area.nat.localize h18.plus
    let h34 := h33.here
    let h37 := h24.down h33
    let h39 := Area.nat.localize h33.plus
    let h40 := h39.here
    let h58 := ((((((((h6.here).down h8).down h10).down h12).down h15).down h18).down h33).down h39).call h40
    let h67 := ((h19.down h33).down h39).call h40
    let h68 := ((h58.call (h34.down h39)).call (((h30.down h33).down h39).call h40)).call h67
    let h69 := ((h40.is (((((h12.here).down h15).down h18).down h33).down h39)).neg).imp h68
    let h71 := h39.every ((((Built.less.localize h39.plus).call h40).call (h37.down h39)).imp h69)
    let h74 := (h29.call h19).and (h33.any ((((Built.less.localize h33.plus).call h34).call h37).and h71))
    exact Live.close (h6.lam (h8.lam (h10.lam (h12.lam (h15.lam (h18.lam ((h29.call h30).and h74)))))))
  decide

theorem Built.sim_Chorus_infinite : Built (@TreeColors.Chorus.infinite) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (h1.arr (h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h14 := Area.nat.localize h12.plus
    let h16 := h14.arr (h14.arr h14)
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.here
    let h25 := (((((h6.here).down h8).down h10).down h12).down h16).down h18
    let h30 := ((((h8.here).down h10).down h12).down h16).down h18
    let h34 := (((h10.here).down h12).down h16).down h18
    let h37 := ((h12.here).down h16).down h18
    let h39 := (h16.here).down h18
    let h40 := h39.call h19
    let h41 := (((((Built.sim_Chorus_beat.localize h18.plus).call h25).call h30).call h34).call h37).call h40
    let h48 := h18.every (h41.call (h39.call (((Built.add.localize h18.plus).call h19).call (Live.nat 1 h18.plus))))
    exact Live.close (h6.lam (h8.lam (h10.lam (h12.lam (h16.any h48)))))
  decide

theorem Built.sim_Chorus_conflict : Built (@TreeColors.Chorus.conflict) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (h1.arr (h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h14 := ((h6.here).down h8).down h10
    let h16 := (h8.here).down h10
    let h21 := Area.nat.localize h10.plus
    let h22 := h21.here
    let h25 := h16.down h21
    let h32 := (((Built.sim_Chorus_infinite.localize h21.plus).call (h14.down h21)).call h25).call (h11.down h21)
    let h35 := h21.every ((((Built.less.localize h21.plus).call h22).call h25).imp (h32.call h22))
    let h36 := ((((((Built.sim_Chorus_infinite.localize h10.plus).call h14).call h16).call h11).call h16).neg).and h35
    exact Live.close (h6.lam (h8.lam (h10.lam h36)))
  decide

theorem Built.sim_Chorus_lasts : Built (@TreeColors.Chorus.lasts) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (h1.arr (h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h14 := Area.nat.localize h12.plus
    let h16 := h14.arr (h14.arr h14)
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.here
    let h30 := (((((h6.here).down h8).down h10).down h12).down h16).down h18
    let h35 := ((((h8.here).down h10).down h12).down h16).down h18
    let h39 := (((h10.here).down h12).down h16).down h18
    let h42 := (h16.here).down h18
    let h43 := h42.call h19
    let h44 := (((((Built.sim_Chorus_beat.localize h18.plus).call h30).call h35).call h39).call h35).call h43
    let h50 := h44.call (h42.call (((Built.add.localize h18.plus).call h19).call (Live.nat 1 h18.plus)))
    let h52 := h18.every ((((Built.less.localize h18.plus).call h19).call (((h12.here).down h16).down h18)).imp h50)
    exact Live.close (h6.lam (h8.lam (h10.lam (h12.lam (h16.any h52)))))
  decide

theorem Built.sim_Chorus_limit : Built (@TreeColors.Chorus.limit) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h10 := ((h1.here).down h4).down h6
    let h13 := Area.nat.localize h6.plus
    let h18 := h13.arr (h13.arr (h13.arr (h13.arr (Area.prop.localize h6.plus))))
    let h19 := h18.here
    let h22 := h10.down h18
    let h24 := h7.down h18
    let h31 := ((h4.here).down h6).down h18
    let h33 := (((((Built.sim_Chorus_lasts.localize h18.plus).call h19).call h22).call h24).call h31).neg
    let h35 := h18.every (((((Built.sim_Chorus_conflict.localize h18.plus).call h19).call h22).call h24).imp h33)
    let h38 := h4.lam (h6.every ((((Built.sim_Machine_Output.localize h6.plus).call h10).call h7).imp h35))
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call h38))
  decide

theorem Built.sim_Revision_causal : Built (@TreeColors.Revision.causal) (10000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.bool.localize (fun _ : Unit => digit 0))
    let h4 := h3.arr h3
    let h8 := (Area.nat.localize h4.plus).arr (Area.bool.localize h4.plus)
    let h12 := (Area.nat.localize h8.plus).arr (Area.bool.localize h8.plus)
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.here
    let h20 := ((h8.here).down h12).down h14
    let h22 := (h12.here).down h14
    let h26 := (((h4.here).down h8).down h12).down h14
    let h31 := ((h26.call h20).call h15).is ((h26.call h22).call h15)
    let h33 := h14.every (((((Live.sim_Agree (Area.bool.localize h14.plus)).call h15).call h20).call h22).imp h31)
    exact Live.close (h4.lam (h8.every (h12.every h33)))
  decide

theorem Built.sim_Revision_flips : Built (@TreeColors.Revision.flips) (100000000) := by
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
    let h24 := Built.add.localize h17.plus
    let h29 := Live.nat 1 h17.plus
    let h34 := ((h20.call h18).is (h20.call ((h24.call h18).call h29))).ite (Live.nat 0 h17.plus) h29
    let h38 := h9.every (h17.every ((h21.call (h18.succ)).is ((h24.call (h21.call h18)).call h34)))
    refine Live.close (Live.solve (h5.lam ((h9.every (((h11.call h10).call h13).is h13)).and h38)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Revision.flips.eq_1,t0]
      | succ m ih => rw [TreeColors.Revision.flips.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Revision.flips.eq_1,@TreeColors.Revision.flips.eq_2⟩
  decide

theorem Built.sim_Revision_bit : Built (@TreeColors.Revision.bit) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h8 := (((Built.mod.localize h1.plus).call (h1.here)).call (Live.nat 2 h1.plus)).is (Live.nat 1 h1.plus)
    exact Live.close (h1.lam (h8.decideProp))
  decide

theorem Built.sim_Revision_runs : Built (@TreeColors.Revision.runs) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h7 := (Area.nat.localize h3.plus).arr (Area.bool.localize h3.plus)
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.here
    let h15 := ((h3.here).down h7).down h10
    let h17 := (Built.sim_Machine_Eval.localize h10.plus).call ((Built.sim_Scan_Box_p.localize h10.plus).call h15)
    let h23 := (((h1.here).down h3).down h7).down h10
    let h25 := Live.nat 0 h10.plus
    let h27 := (((h17.call ((Built.sim_Scan_Box_e.localize h10.plus).call h15)).call h23).call h25).call h25
    let h30 := Area.nat.localize h10.plus
    let h31 := h30.here
    let h37 := ((Built.sim_Scan_read.localize h30.plus).call (h15.down h30)).call (((h7.here).down h10).down h30)
    let h39 := h11.down h30
    let h46 := h39.call (((Built.add.localize h30.plus).call h31).call (Live.nat 1 h30.plus))
    let h50 := h10.lam ((h27.call (h11.call h25)).and (h30.every (((h37.call h31).call (h39.call h31)).call h46)))
    exact Live.close (h1.lam (h3.lam (h7.lam h50)))
  decide

theorem Built.sim_Revision_learns : Built (@TreeColors.Revision.learns) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h7 := (Area.nat.localize h3.plus).arr (Area.bool.localize h3.plus)
    let h8 := h7.arr h7
    let h9 := h8.here
    let h14 := (Area.nat.localize h8.plus).arr (Area.bool.localize h8.plus)
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.arr h16
    let h18 := h17.here
    let h24 := (Built.sim_Revision_runs.localize h17.plus).call (((((h1.here).down h3).down h8).down h14).down h17)
    let h29 := (h14.here).down h17
    let h32 := Area.nat.localize h17.plus
    let h34 := Area.nat.localize h32.plus
    let h35 := h34.here
    let h52 := (Built.sim_Revision_bit.localize h34.plus).call (((h18.down h32).down h34).call h35)
    let h53 := ((((((h9.down h14).down h17).down h32).down h34).call ((h29.down h32).down h34)).call h35).is h52
    let h56 := h32.any (h34.every ((((Built.upto.localize h34.plus).call ((h32.here).down h34)).call h35).imp h53))
    let h58 := h17.any ((((h24.call ((((h3.here).down h8).down h14).down h17)).call h29).call h18).and h56)
    exact Live.close (h1.lam (h3.lam (h8.lam (((Built.sim_Revision_causal.localize h8.plus).call h9).and (h14.every h58)))))
  decide

theorem Built.sim_Revision_enough : Built (@TreeColors.Revision.enough) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h9 := (Area.nat.localize h5.plus).arr (Area.bool.localize h5.plus)
    let h10 := h9.arr h9
    let h11 := h10.here
    let h18 := ((h3.here).down h5).down h10
    let h19 := ((Built.sim_Revision_learns.localize h10.plus).call ((((h1.here).down h3).down h5).down h10)).call h18
    let h23 := (Area.nat.localize h10.plus).arr (Area.bool.localize h10.plus)
    let h25 := Area.nat.localize h23.plus
    let h32 := ((h11.down h23).down h25).call ((h23.here).down h25)
    let h34 := ((Built.sim_Revision_flips.localize h25.plus).call h32).call (h25.here)
    let h40 := h25.every (((Built.upto.localize h25.plus).call h34).call ((((h5.here).down h10).down h23).down h25))
    exact Live.close (h1.lam (h3.lam (h5.lam (h10.any ((h19.call h11).and (h23.every h40))))))
  decide

theorem Built.sim_Revision_score : Built (@TreeColors.Revision.score) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h9 := ((h1.here).down h3).down h5
    let h11 := (h3.here).down h5
    let h17 := Area.nat.localize h5.plus
    let h18 := h17.here
    let h24 := (((Built.sim_Revision_enough.localize h17.plus).call (h9.down h17)).call (h11.down h17)).call h18
    let h30 := h17.every (h24.imp (((Built.upto.localize h17.plus).call (h6.down h17)).call h18))
    let h31 := ((((Built.sim_Revision_enough.localize h5.plus).call h9).call h11).call h6).and h30
    exact Live.close (h1.lam (h3.lam (h5.lam ((((Built.sim_Scan_Size.localize h5.plus).call h9).call h11).and h31))))
  decide

theorem Built.sim_Revision_worst : Built (@TreeColors.Revision.worst) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.sim_Scan_Box.localize h4.plus
    let h12 := ((Built.sim_Revision_score.localize h6.plus).call (((h1.here).down h4).down h6)).call (h6.here)
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam (h6.any (h12.call ((h4.here).down h6))))))
  decide

theorem Built.sim_fiftyThirdEntry : Built (@TreeColors.fiftyThirdEntry) (100000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftySecondEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Reset_last.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_fiftyFourthEntry : Built (@TreeColors.fiftyFourthEntry) (1000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftyThirdEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Chorus_limit.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_fiftyFifthEntry : Built (@TreeColors.fiftyFifthEntry) (10000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftyFourthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Revision_worst.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 560 in
theorem victory55 : 2^TreeColors.fiftyFifthEntry < capacitor :=
  affordable Built.sim_fiftyFifthEntry (q:=280) (by decide) (by decide)

end
end Kinetic
