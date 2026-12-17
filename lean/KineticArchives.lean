import KineticNetwork

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Drops_Can : Built (@TreeColors.Drops.Can) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h11 := h7.arr (h7.arr (h7.arr (Area.prop.localize h5.plus)))
    let h12 := h11.here
    let h13 := Area.nat.localize h11.plus
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.here
    let h18 := (h12.down h13).down h15
    let h19 := (h13.here).down h15
    let h26 := Area.nat.localize h15.plus
    let h28 := Area.nat.localize h26.plus
    let h29 := h28.here
    let h31 := (h18.down h26).down h28
    let h33 := (h19.down h26).down h28
    let h36 := (h16.down h26).down h28
    let h38 := (h26.here).down h28
    let h40 := Built.add.localize h28.plus
    let h42 := Live.nat 1 h28.plus
    let h44 := h31.call ((h40.call h33).call h42)
    let h54 := (h44.call ((h40.call h36).call h42)).call ((h40.call ((h40.call h38).call h29)).call h42)
    let h58 := h26.every (h28.every ((((h31.call h33).call h36).call h38).imp (((h44.call h36).call h29).imp h54)))
    let h68 := (h5.here).down h11
    let h69 := ((h12.call ((((h1.here).down h3).down h5).down h11)).call (((h3.here).down h5).down h11)).call h68
    let h70 := (h13.every (h15.every h58)).imp h69
    let h72 := h11.every ((h13.every (h15.every (((h18.call h19).call h16).call (Live.nat 0 h15.plus)))).imp h70)
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.lam h72))) ?_)
    intro _
    funext b0 b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Drops.Can) (@TreeColors.Drops.Can.done) (@TreeColors.Drops.Can.test)
    intro m r h0 h1
    induction m with
    | @done x0 x1 => exact h0 x0 x1
    | @test x0 x1 x2 x3 _x4 _x5 ih0 ih1 => exact h1 x0 x1 x2 x3 ih0 ih1
  decide

theorem Built.sim_Drops_coversAll : Built (@TreeColors.Drops.coversAll) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h23 := ((Built.add.localize h8.plus).call h16).call (Live.nat 1 h8.plus)
    let h27 := (((Built.sim_Drops_Can.localize h8.plus).call h23).call ((h6.here).down h8)).call h9
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every ((h17.call h9).imp h27)))))
  decide

theorem Built.sim_Drops_price : Built (@TreeColors.Drops.price) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Drops_coversAll.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Levels_launch : Built (@TreeColors.Levels.launch) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.arr h7
    let h10 := h6.arr (h8.arr h8)
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.arr h12
    let h14 := h13.arr h13
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.arr h16
    let h19 := Area.nat.localize h17.plus
    let h20 := h19.here
    let h26 := ((h14.here).down h17).down h19
    let h32 := (h17.here).down h19
    let h35 := (h26.call (((((((h4.here).down h10).down h14).down h17).down h19).call h26).call h32)).call h20
    let h38 := ((Built.add.localize h19.plus).call h35).call (Live.nat 1 h19.plus)
    let h43 := h19.lam ((((((((h10.here).down h14).down h17).down h19).call h38).call h26).call h32).call h20)
    exact Live.close (h4.lam (h10.lam (h14.lam (h17.lam h43))))
  decide

theorem Built.sim_Levels_boost : Built (@TreeColors.Levels.boost) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.arr h7
    let h9 := h8.arr h8
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.arr h13
    let h15 := h14.arr h14
    let h16 := h15.arr h15
    let h17 := h16.arr h16
    let h19 := Area.nat.localize h17.plus
    let h20 := h19.arr h19
    let h21 := h20.arr h20
    let h22 := h21.arr h21
    let h29 := Area.nat.localize h22.plus
    let h31 := Area.nat.localize h29.plus
    let h32 := h31.arr h31
    let h33 := h32.arr h32
    let h34 := h33.arr h33
    let h41 := ((Live.sim_repeatOp (h34.arr h34)).call ((((h11.here).down h17).down h22).down h29)).call (h29.here)
    let h47 := h29.lam ((h41.call (((h17.here).down h22).down h29)).call ((h22.here).down h29))
    let h48 := ((Built.sim_Levels_launch.localize h22.plus).call ((((h4.here).down h11).down h17).down h22)).call h47
    exact Live.close (h4.lam (h11.lam (h17.lam (h22.lam h48))))
  decide

theorem Built.sim_Archives_answer : Built (@TreeColors.Archives.answer) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h5 := h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h10 := Area.sim_Desk_Cmd.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.here
    let h18 := ((h8.here).down h10).down h12
    let h19 := h18.down h14
    let h21 := (h10.here).down h12
    let h22 := h21.down h14
    let h24 := h13.down h14
    let h26 := ((((Built.sim_Desk_Solves.localize h14.plus).call h19).call h22).call h24).call h15
    let h29 := (((h5.here).down h8).down h10).down h12
    let h45 := ((h14.any h26).neg).imp ((((h29.call h18).call h21).call h13).is (Live.nat 0 h12.plus))
    let h46 := (h14.every (h26.imp (((((h29.down h14).call h19).call h22).call h24).is (h15.succ)))).and h45
    refine Live.close (Live.solve (h5.lam (h8.every (h10.every (h12.every h46)))) ?_)
    intro _ g
    dsimp only
    have r (f p n) : TreeColors.Archives.answer f p n =
        TreeColors.Archives.table f (TreeColors.Exchange.address p n) :=
      (TreeColors.Exchange.lookup _ _ _ _).symm
    constructor
    · intro h
      funext f p n
      rw [r]
      by_cases t : ∃ y, TreeColors.Desk.Solves f p n y
      · obtain ⟨v,a⟩ := t
        exact (TreeColors.Archives.returned.mpr a).trans ((h f p n).1 v a).symm
      exact (TreeColors.Archives.noAnswer.mpr t).trans ((h f p n).2 t).symm
    rintro rfl f p n
    rw [r]
    exact ⟨fun _ a => TreeColors.Archives.returned.mpr a,TreeColors.Archives.noAnswer.mpr⟩
  decide

theorem Built.sim_Archives_table : Built (@TreeColors.Archives.table) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.here
    let h7 := (Built.sim_Archives_answer.localize h2.plus).call h3
    exact Live.close (h2.lam (((Built.sim_Exchange_hub.localize h2.plus).call h3).call h7))
  decide

theorem Built.sim_Archives_archive : Built (@TreeColors.Archives.archive) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h5 := h2.arr ((Area.sim_Levels_Plan.localize (fun _ : Unit => digit 0)).arr h2)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h9 := h8.here
    let h10 := (h5.here).down h8
    let h15 := (Built.sim_Archives_table.localize h8.plus).call h9
    let h20 := (Area.nat.localize h8.plus).arr (Area.sim_Levels_Plan.localize h8.plus)
    let h21 := h20.here
    let h22 := h10.down h20
    let h23 := h9.down h20
    let h31 := Area.sim_Desk_Cmd.localize h20.plus
    let h40 := (Built.sub.localize h31.plus).call ((Built.sim_Desk_depth.localize h31.plus).call (h31.here))
    let h44 := ((h22.down h31).call (h23.down h31)).call ((h21.down h31).call (h40.call (Live.nat 1 h31.plus)))
    let h46 := ((Built.sim_Exchange_hub.localize h20.plus).call h23).call (h31.lam h44)
    let h47 := (Built.sim_Archives_table.localize h20.plus).call h46
    let h49 := h20.every (((h22.call h23).call ((Built.sim_Levels_Plan_fan.localize h20.plus).call h21)).is h47)
    let h50 := h8.every h49
    let h52 := h5.lam ((h8.every (((h10.call h9).call (Built.sim_Levels_Plan_bud.localize h8.plus)).is h15)).and h50)
    refine Live.close (Live.solve h52 ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g p
      induction p with
      | bud => exact (a g).symm
      | fan c ih => rw [TreeColors.Archives.archive,b];simp only [ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Archives.archive.eq_1,@TreeColors.Archives.archive.eq_2⟩
  decide

theorem Built.sim_Archives_catalogue : Built (@TreeColors.Archives.catalogue) (100000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h7 := (h2.arr h2).arr (h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2))
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.arr h13
    let h16 := Area.sim_Desk_Cmd.localize h14.plus
    let h25 := ((h11.here).down h14).down h16
    let h26 := ((Built.sim_Levels_calls.localize h16.plus).call ((((h7.here).down h11).down h14).down h16)).call h25
    let h28 := h26.call ((h14.here).down h16)
    let h32 := ((Built.sim_Blueprints_plan.localize h16.plus).call h28).call (h16.here)
    let h36 := h11.lam (h14.lam (h16.lam (((Built.sim_Archives_archive.localize h16.plus).call h28).call h32)))
    exact Live.close (h7.lam h36)
  decide

theorem Built.sim_Levels_directory : Built (@TreeColors.Levels.directory) (1000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h3 := Built.sim_Levels_engine85.localize (fun _ : Unit => digit 0)
    let h5 := Built.sim_Levels_control85.localize (fun _ : Unit => digit 0)
    let h6 := ((Built.sim_Levels_agenda.localize (fun _ : Unit => digit 0)).call h3).call h5
    exact Live.close ((Built.sim_Levels_calls.localize (fun _ : Unit => digit 0)).call h6)
  decide

theorem Built.sim_Levels_source87 : Built (@TreeColors.Levels.source87) (10000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h7 := h6.here
    let h10 := (h3.here).down h6
    let h12 := ((Built.sim_Levels_directory.localize h6.plus).call h10).call h7
    let h18 := Built.sim_Levels_control85.localize h6.plus
    let h19 := ((Built.sim_Levels_agenda.localize h6.plus).call (Built.sim_Levels_engine85.localize h6.plus)).call h18
    let h22 := (((Built.sim_Archives_catalogue.localize h6.plus).call h19).call h10).call h7
    exact Live.close (h3.lam (h6.lam (((Built.sim_Exchange_hub.localize h6.plus).call h12).call h22)))
  decide

theorem Built.sim_Levels_engine87 : Built (@TreeColors.Levels.engine87) (100000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source87.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_mobilize.localize (fun _ : Unit => digit 0)
    let h6 := Built.sim_Levels_engine86.localize (fun _ : Unit => digit 0)
    exact Live.close ((((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4).call h6)
  decide

theorem Built.sim_Levels_control87 : Built (@TreeColors.Levels.control87) (1000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control86.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine87.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Drops_run : Built (@TreeColors.Drops.run) (10000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Drops_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Infill_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control87.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_eightySeventhEntry : Built (@TreeColors.eightySeventhEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightySixthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Drops_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 816 in
theorem victory87 : 2^TreeColors.eightySeventhEntry < capacitor :=
  affordable Built.sim_eightySeventhEntry (q:=408) (by decide) (by decide)

end
end Kinetic
