import KineticTaken

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Scripts_meaning : Built (@TreeColors.Scripts.meaning) (10000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h6 := h3.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h3)
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h10 := h9.arr h9
    let h11 := h10.here
    let h12 := (h6.here).down h10
    let h13 := h12.call h11
    let h16 := Area.nat.localize h10.plus
    let h17 := h16.arr h16
    let h26 := Area.sim_Desk_Cmd.localize h10.plus
    let h27 := h26.here
    let h28 := h12.down h26
    let h29 := h11.down h26
    let h30 := h28.call h29
    let h34 := Area.nat.localize h26.plus
    let h35 := h34.arr h34
    let h36 := h35.here
    let h41 := h27.down h35
    let h42 := ((Built.sim_Blueprints_plan.localize h35.plus).call h36).call h41
    let h44 := h35.lam (((Built.sim_Relative_alongTree.localize h35.plus).call h36).call h42)
    let h47 := h10.every (h26.every ((h30.call ((Built.sim_Desk_Cmd_call.localize h26.plus).call h27)).is h44))
    let h48 := Area.sim_Desk_Cmd.localize h26.plus
    let h49 := h48.here
    let h50 := h28.down h48
    let h51 := h29.down h48
    let h54 := h27.down h48
    let h58 := Area.nat.localize h48.plus
    let h59 := h58.arr h58
    let h63 := (h50.down h59).call (h51.down h59)
    let h70 := h59.lam ((h63.call (h49.down h59)).call ((h63.call (h54.down h59)).call (h59.here)))
    let h71 := ((h50.call h51).call (((Built.sim_Desk_Cmd_seq.localize h48.plus).call h54).call h49)).is h70
    let h79 := Area.nat.localize h35.plus
    let h81 := Area.nat.localize h79.plus
    let h90 := (((h28.down h35).down h79).call ((h29.down h35).down h79)).call (h41.down h79)
    let h95 := h79.lam ((((Live.sim_repeatOp (h81.arr h81)).call h90).call (h79.here)).call (h36.down h79))
    let h97 := h35.lam ((Built.sim_Relative_cap.localize h35.plus).call h95)
    let h100 := h10.every (h26.every ((h30.call ((Built.sim_Desk_Cmd_loop.localize h26.plus).call h27)).is h97))
    let h103 := Live.no h26.plus
    let h111 := Live.no h48.plus
    let h114 := Area.sim_Desk_Cmd.localize h48.plus
    let h120 := ((Built.sim_Desk_Cmd_seq.localize h114.plus).call (h49.down h114)).call (h114.here)
    let h133 := (h30.call h27).is (h35.lam h36)
    let h134 := (h48.every ((h54.is ((Built.sim_Desk_Cmd_loop.localize h48.plus).call h49)).imp h111)).imp h133
    let h135 := (h48.every (h114.every (((h54.down h114).is h120).imp (Live.no h114.plus)))).imp h134
    let h136 := (h48.every ((h54.is ((Built.sim_Desk_Cmd_call.localize h48.plus).call h49)).imp h111)).imp h135
    let h137 := ((h27.is (Built.sim_Desk_Cmd_inc.localize h26.plus)).imp h103).imp h136
    let h140 := h10.every (h26.every (((h27.is (Built.sim_Desk_Cmd_ask.localize h26.plus)).imp h103).imp h137))
    let h143 := h47.and ((h10.every (h26.every (h48.every h71))).and (h100.and h140))
    let h144 := (h10.every ((h13.call (Built.sim_Desk_Cmd_inc.localize h10.plus)).is h11)).and h143
    let h145 := (h10.every ((h13.call (Built.sim_Desk_Cmd_ask.localize h10.plus)).is (h17.lam (h17.here)))).and h144
    refine Live.close (Live.solve (h6.lam h145) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b,c,d,e,q⟩
      funext H p
      induction p with
      | ask => exact (a H).symm
      | inc => exact (b H).symm
      | call x ih => exact (c H x).symm
      | seq x y ix iy => rw [TreeColors.Scripts.meaning,d,ix,iy]
      | loop x ix => rw [TreeColors.Scripts.meaning,e,ix]
      | _ => rw [TreeColors.Scripts.meaning,q] <;> first | rfl | intros; contradiction
    rintro rfl
    exact ⟨@TreeColors.Scripts.meaning.eq_1,@TreeColors.Scripts.meaning.eq_2,@TreeColors.Scripts.meaning.eq_3,
      @TreeColors.Scripts.meaning.eq_4,@TreeColors.Scripts.meaning.eq_5,@TreeColors.Scripts.meaning.eq_6⟩
  decide

theorem Built.sim_Scripts_menu : Built (@TreeColors.Scripts.menu) (100000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := (h2.arr h2).arr (h2.arr (h1.arr h2))
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h10 := h9.arr h9
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.arr h12
    let h14 := h13.here
    let h16 := ((h6.here).down h10).down h13
    let h17 := (h10.here).down h13
    let h25 := Area.nat.localize h13.plus
    let h26 := h25.here
    let h28 := h17.down h25
    let h30 := h14.down h25
    let h37 := (Built.sim_OwnCode_decode.localize h25.plus).call h26
    let h39 := (((Built.sim_Scripts_meaning.localize h25.plus).call h28).call h37).call h30
    let h43 := h10.every (h13.every (h25.every (((((h16.down h25).call h28).call h30).call (h26.succ)).is h39)))
    let h44 := (h10.every (h13.every ((((h16.call h17).call h14).call (Live.nat 0 h13.plus)).is h14))).and h43
    refine Live.close (Live.solve (h6.lam h44) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 m
      induction m with
      | zero => rw [TreeColors.Scripts.menu.eq_1,t0]
      | succ m ih => rw [TreeColors.Scripts.menu.eq_2,t1]
    rintro rfl
    exact ⟨@TreeColors.Scripts.menu.eq_1,@TreeColors.Scripts.menu.eq_2⟩
  decide

theorem Built.sim_Scripts_book : Built (@TreeColors.Scripts.book) (1000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h12 := ((Built.sim_Scripts_menu.localize h6.plus).call ((h3.here).down h6)).call (h6.here)
    exact Live.close (h3.lam (h6.lam ((Built.sim_Relative_cap.localize h6.plus).call h12)))
  decide

theorem Built.sim_Levels_source90 : Built (@TreeColors.Levels.source90) (100000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h14 := ((Built.sim_Levels_source89.localize h6.plus).call ((h3.here).down h6)).call (h6.here)
    let h15 := ((Built.sim_Scripts_book.localize h6.plus).call (Built.sim_Relative_full.localize h6.plus)).call h14
    exact Live.close (h3.lam (h6.lam h15))
  decide

theorem Built.sim_Levels_growth90 : Built (@TreeColors.Levels.growth90) (1000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source90.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_growth89.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_engine90 : Built (@TreeColors.Levels.engine90) (10000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine89.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_growth90.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control90 : Built (@TreeColors.Levels.control90) (100000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control89.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine90.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Scales_possible : Built (@TreeColors.Scales.possible) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h11 := ((Built.mul.localize h3.plus).call (Live.nat 2 h3.plus)).call ((h1.here).down h3)
    let h15 := (Built.upto.localize h3.plus).call (((Built.add.localize h3.plus).call h11).call (Live.nat 1 h3.plus))
    let h22 := h1.lam (h3.lam (h15.call (((Built.power.localize h3.plus).call (Live.nat 3 h3.plus)).call (h3.here))))
    refine Live.close (Live.congr h22 ?_)
    intro _
    funext a b
    exact propext TreeColors.Scales.sharp.symm
  decide

theorem Built.sim_Scales_enough : Built (@TreeColors.Scales.enough) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h23 := (h17.call h9).imp (((Built.sim_Scales_possible.localize h8.plus).call h9).call ((h6.here).down h8))
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every h23))))
  decide

theorem Built.sim_Scales_price : Built (@TreeColors.Scales.price) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Scales_enough.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Scales_run : Built (@TreeColors.Scales.run) (1000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Scales_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Deletion_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control90.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_ninetiethEntry : Built (@TreeColors.ninetiethEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightyNinthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Scales_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 840 in
theorem victory90 : 2^TreeColors.ninetiethEntry < capacitor :=
  affordable Built.sim_ninetiethEntry (q:=420) (by decide) (by decide)

end
end Kinetic
