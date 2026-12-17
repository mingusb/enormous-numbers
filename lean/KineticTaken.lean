import KineticWeave

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Deletion_correct : Built (@TreeColors.Deletion.correct) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    refine Live.close (Live.congr (h1.lam (h3.lam (((Built.less.localize h3.plus).call ((h1.here).down h3)).call (h3.here)))) ?_)
    intro _
    funext a b
    exact propext TreeColors.Deletion.sharp.symm
  decide

theorem Built.sim_Deletion_supports : Built (@TreeColors.Deletion.supports) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h23 := (h17.call h9).imp (((Built.sim_Deletion_correct.localize h8.plus).call h9).call ((h6.here).down h8))
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every h23))))
  decide

theorem Built.sim_Deletion_price : Built (@TreeColors.Deletion.price) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Deletion_supports.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Relative_cap : Built (@TreeColors.Relative.cap) (10000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h7 := (Built.sim_OwnCode_weave.localize h3.plus).call (h3.here)
    exact Live.close (h3.lam ((Built.sim_OwnCode_newRow.localize h3.plus).call h7))
  decide

theorem Built.sim_Relative_alongTree : Built (@TreeColors.Relative.alongTree) (100000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h5 := h2.arr ((Area.sim_Levels_Plan.localize (fun _ : Unit => digit 0)).arr h2)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h9 := h8.here
    let h10 := (h5.here).down h8
    let h15 := (Built.sim_OwnCode_newRow.localize h8.plus).call h9
    let h20 := (Area.nat.localize h8.plus).arr (Area.sim_Levels_Plan.localize h8.plus)
    let h21 := h20.here
    let h22 := h10.down h20
    let h23 := h9.down h20
    let h29 := Area.nat.localize h20.plus
    let h37 := h29.lam (((h22.down h29).call (h23.down h29)).call ((h21.down h29).call (h29.here)))
    let h38 := (Built.sim_Relative_cap.localize h20.plus).call h37
    let h40 := h20.every (((h22.call h23).call ((Built.sim_Levels_Plan_fan.localize h20.plus).call h21)).is h38)
    let h41 := h8.every h40
    let h43 := h5.lam ((h8.every (((h10.call h9).call (Built.sim_Levels_Plan_bud.localize h8.plus)).is h15)).and h41)
    refine Live.close (Live.solve h43 ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g p
      induction p with
      | bud => exact (a g).symm
      | fan c ih => rw [TreeColors.Relative.alongTree,b];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Relative.alongTree.eq_1,@TreeColors.Relative.alongTree.eq_2⟩
  decide

theorem Built.sim_Relative_listAll : Built (@TreeColors.Relative.listAll) (1000000000000000000000000000) := by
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
    let h18 := h8.down h15
    let h27 := (Built.sim_OwnCode_decode.localize h15.plus).call h16
    let h28 := ((Built.sim_Blueprints_plan.localize h15.plus).call h18).call h27
    let h29 := ((Built.sim_Relative_alongTree.localize h15.plus).call h18).call h28
    let h32 := h7.every (h15.every ((((h9.down h15).call h18).call (h16.succ)).is h29))
    refine Live.close (Live.solve (h4.lam ((h7.every (((h9.call h8).call (Live.nat 0 h7.plus)).is h8)).and h32)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Relative.listAll.eq_1,t0]
      | succ m ih => rw [TreeColors.Relative.listAll.eq_2,t1]
    rintro rfl
    exact ⟨@TreeColors.Relative.listAll.eq_1,@TreeColors.Relative.listAll.eq_2⟩
  decide

theorem Built.sim_Relative_full : Built (@TreeColors.Relative.full) (10000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := (Built.sim_Relative_listAll.localize h2.plus).call (h2.here)
    exact Live.close (h2.lam ((Built.sim_Relative_cap.localize h2.plus).call h6))
  decide

theorem Built.sim_Levels_source89 : Built (@TreeColors.Levels.source89) (1000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h12 := ((Built.sim_Levels_source88.localize h6.plus).call ((h3.here).down h6)).call (h6.here)
    exact Live.close (h3.lam (h6.lam ((Built.sim_Relative_full.localize h6.plus).call h12)))
  decide

theorem Built.sim_Levels_growth89 : Built (@TreeColors.Levels.growth89) (10000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source89.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_growth88.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_engine89 : Built (@TreeColors.Levels.engine89) (100000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine88.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_growth89.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control89 : Built (@TreeColors.Levels.control89) (1000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control88.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine89.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Deletion_run : Built (@TreeColors.Deletion.run) (10000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Deletion_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_OwnCode_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control89.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_eightyNinthEntry : Built (@TreeColors.eightyNinthEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightyEighthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Deletion_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 832 in
theorem victory89 : 2^TreeColors.eightyNinthEntry < capacitor :=
  affordable Built.sim_eightyNinthEntry (q:=416) (by decide) (by decide)

end
end Kinetic
