import KineticPackage

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Bracket_insert : Built (@TreeColors.Bracket.insert) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h1.arr h2
    let h5 := h2.arr (h3.arr h3)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h10 := Area.nat.localize h8.plus
    let h12 := h10.arr (h10.arr h10)
    let h13 := h12.here
    let h15 := ((h5.here).down h8).down h12
    let h16 := (h8.here).down h12
    let h24 := Area.nat.localize h12.plus
    let h25 := h24.here
    let h29 := h13.down h24
    let h35 := h24.every (((((h15.down h24).call (h16.down h24)).call h29).call (h25.succ)).is (h29.call h25))
    let h37 := h8.every (h12.every h35)
    let h39 := h5.lam ((h8.every (h12.every ((((h15.call h16).call h13).call (Live.nat 0 h12.plus)).is h16))).and h37)
    refine Live.close (Live.solve h39 ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 m
      induction m with
      | zero => rw [TreeColors.Bracket.insert.eq_1,t0]
      | succ m ih => rw [TreeColors.Bracket.insert.eq_2,t1]
    rintro rfl
    exact ⟨@TreeColors.Bracket.insert.eq_1,@TreeColors.Bracket.insert.eq_2⟩
  decide

theorem Built.sim_Levels_gather : Built (@TreeColors.Levels.gather) (100000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h9 := h6.arr (h7.arr h7)
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.arr h11
    let h13 := h12.arr h12
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.arr h15
    let h17 := h16.here
    let h21 := Area.nat.localize h16.plus
    let h34 := h17.down h21
    let h35 := ((((((h4.here).down h9).down h13).down h16).down h21).call (((h13.here).down h16).down h21)).call h34
    let h37 := h21.lam ((((((h9.here).down h13).down h16).down h21).call (h21.here)).call h35)
    let h38 := ((Built.sim_Bracket_insert.localize h16.plus).call h17).call h37
    refine Live.close (Live.congr (h4.lam (h9.lam (h13.lam (h16.lam ((Built.sim_Relative_cap.localize h16.plus).call h38))))) ?_)
    intro _
    funext V F U f
    unfold TreeColors.Levels.gather
    apply congrArg TreeColors.Relative.cap
    funext n
    cases n <;> rfl
  decide

theorem Built.sim_Parcels_enough : Built (@TreeColors.Parcels.enough) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h21 := Live.nat 2 h8.plus
    let h26 := ((Built.mul.localize h8.plus).call h21).call (((Built.power.localize h8.plus).call h21).call h9)
    let h32 := ((Built.add.localize h8.plus).call ((h6.here).down h8)).call (Live.nat 1 h8.plus)
    let h37 := h4.lam (h6.lam (h8.every ((h17.call h9).imp (((Built.upto.localize h8.plus).call h26).call h32))))
    refine Live.close (Live.congr (h2.lam h37) ?_)
    intro _
    funext f n b
    apply propext
    exact ⟨fun h k p => (TreeColors.Parcels.sharp k b).mpr (h k p),
      fun h k p => (TreeColors.Parcels.sharp k b).mp (h k p)⟩
  decide

theorem Built.sim_Parcels_price : Built (@TreeColors.Parcels.price) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Parcels_enough.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_arrows : Built (@TreeColors.arrows) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr (h1.arr (h1.arr h1))
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h8 := (h4.here).down h6
    let h12 := Area.nat.localize h6.plus
    let h13 := h12.here
    let h15 := h7.down h12
    let h18 := h12.lam (((Built.mul.localize h12.plus).call h15).call h13)
    let h21 := h8.down h12
    let h25 := Area.nat.localize h12.plus
    let h33 := ((h21.down h25).call (h15.down h25)).call (h13.down h25)
    let h36 := Live.nat 1 h25.plus
    let h38 := h25.lam ((((Live.sim_repeatOp (Area.nat.localize h25.plus)).call h33).call (h25.here)).call h36)
    let h41 := h6.every (h12.every (((h21.call h15).call (h13.succ)).is h38))
    refine Live.close (Live.solve (h4.lam ((h6.every (((h8.call h7).call (Live.nat 0 h6.plus)).is h18)).and h41)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.arrows.eq_1,t0];rfl
      | succ m ih => rw [TreeColors.arrows.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.arrows.eq_1,@TreeColors.arrows.eq_2⟩
  decide

theorem Built.sim_PlotScale_unit : Built (@TreeColors.PlotScale.unit) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h8 := ((Built.sub.localize h1.plus).call h2).call (Live.nat 2 h1.plus)
    exact Live.close (h1.lam ((((Built.sim_arrows.localize h1.plus).call h2).call h8).call h2))
  decide

theorem Built.sim_ArrowRows_F : Built (@TreeColors.ArrowRows.F) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h6 := (Live.sim_repeatOp (Area.nat.localize h1.plus)).call (Built.sim_PlotScale_unit.localize h1.plus)
    exact Live.close (h1.lam ((h6.call h2).call h2))
  decide

theorem Built.sim_ArrowRows_Q : Built (@TreeColors.ArrowRows.Q) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := Built.sim_PlotScale_unit.localize h1.plus
    exact Live.close (h1.lam ((((Live.sim_repeatOp (Area.nat.localize h1.plus)).call h5).call (h5.call h2)).call h2))
  decide

theorem Built.sim_ArrowRows_Z : Built (@TreeColors.ArrowRows.Z) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h10 := ((Built.add.localize h1.plus).call h2).call (Live.nat 1 h1.plus)
    let h11 := ((Live.sim_repeatOp (Area.nat.localize h1.plus)).call (Built.sim_ArrowRows_Q.localize h1.plus)).call h10
    exact Live.close (h1.lam (h11.call h2))
  decide

theorem Built.sim_ArrowRows_Y : Built (@TreeColors.ArrowRows.Y) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h7 := ((Live.sim_repeatOp (Area.nat.localize h1.plus)).call (Built.sim_ArrowRows_F.localize h1.plus)).call h2
    exact Live.close (h1.lam (h7.call ((Built.sim_ArrowRows_Z.localize h1.plus).call h2)))
  decide

theorem Built.sim_ArrowRows_step : Built (@TreeColors.ArrowRows.step) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h9 := (Live.sim_repeatOp (Area.nat.localize h4.plus)).call (Built.sim_PlotScale_unit.localize h4.plus)
    exact Live.close (h2.lam (h4.lam ((h9.call (((h2.here).down h4).call h5)).call h5)))
  decide

theorem Built.sim_Altitude_tier : Built (@TreeColors.Altitude.tier) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := h2.arr (h1.arr h2)
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.here
    let h9 := (h4.here).down h7
    let h15 := Area.nat.localize h7.plus
    let h16 := h15.here
    let h17 := h9.down h15
    let h18 := h8.down h15
    let h22 := Area.nat.localize h15.plus
    let h23 := h22.here
    let h30 := ((h17.down h22).call (h18.down h22)).call (h16.down h22)
    let h34 := h22.lam ((((Live.sim_repeatOp (Area.nat.localize h22.plus)).call h30).call h23).call h23)
    let h37 := h7.every (h15.every (((h17.call h18).call (h16.succ)).is h34))
    refine Live.close (Live.solve (h4.lam ((h7.every (((h9.call h8).call (Live.nat 0 h7.plus)).is h8)).and h37)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Altitude.tier.eq_1,t0]
      | succ m ih => rw [TreeColors.Altitude.tier.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Altitude.tier.eq_1,@TreeColors.Altitude.tier.eq_2⟩
  decide

theorem Built.sim_Altitude_scale : Built (@TreeColors.Altitude.scale) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h9 := Area.nat.localize h3.plus
    let h10 := h9.here
    let h11 := h4.down h9
    let h14 := Area.nat.localize h9.plus
    let h15 := h14.here
    let h24 := ((Built.div.localize h14.plus).call h15).call (Live.nat 8 h14.plus)
    let h25 := ((Built.sim_Altitude_tier.localize h14.plus).call ((h11.down h14).call (h10.down h14))).call h24
    let h29 := h9.every ((h11.call (h10.succ)).is (h14.lam (h25.call h15)))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is (Built.sim_ArrowRows_Y.localize h3.plus)).and h29)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Altitude.scale.eq_1,t0]
      | succ m ih => rw [TreeColors.Altitude.scale.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Altitude.scale.eq_1,@TreeColors.Altitude.scale.eq_2⟩
  decide

theorem Built.sim_Summit_count : Built (@TreeColors.Summit.count) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h11 := h4.lam (((Built.sim_Altitude_scale.localize h4.plus).call (((h2.here).down h4).call h5)).call h5)
    exact Live.close (h2.lam h11)
  decide

end
end Kinetic
