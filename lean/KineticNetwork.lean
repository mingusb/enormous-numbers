import KineticBlueprints

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

def cmdIndex (x : TreeColors.Desk.Cmd) (xs : List TreeColors.Desk.Cmd) := xs.idxOf x

theorem Built.cmdIndex : Built (@cmdIndex) (100000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h5 := h1.arr ((h1.list).arr (Area.nat.localize (fun _ : Unit => digit 0)))
    let h7 := Area.sim_Desk_Cmd.localize h5.plus
    let h8 := h7.here
    let h9 := (h5.here).down h7
    let h11 := Area.sim_Desk_Cmd.localize h7.plus
    let h19 := (Area.sim_Desk_Cmd.localize h11.plus).list
    let h20 := h19.here
    let h24 := (h8.down h11).down h19
    let h25 := ((h9.down h11).down h19).call h24
    let h28 := (h11.here).down h19
    let h36 := (h24.is h28).ite (Live.nat 0 h19.plus) ((h25.call h20).succ)
    let h38 := h19.every ((h25.call (((Live.cons (Area.sim_Desk_Cmd.localize h19.plus)).call h28).call h20)).is h36)
    let h41 := (h7.every (((h9.call h8).call (Live.nil h11)).is (Live.nat 0 h7.plus))).and (h7.every (h11.every h38))
    refine Live.close (Live.solve (h5.lam h41) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext x l
      induction l with
      | nil => exact (b x).symm
      | cons y l ih =>
        rw [t,← ih]
        by_cases h : x = y
        · subst y;simp [Kinetic.cmdIndex]
        simp [Kinetic.cmdIndex,List.idxOf_cons,h,Ne.symm h]
    rintro rfl
    refine ⟨fun x => rfl,fun x y l => ?_⟩
    by_cases h : x = y
    · subst y;simp [Kinetic.cmdIndex]
    simp [Kinetic.cmdIndex,List.idxOf_cons,h,Ne.symm h]
  decide

theorem Built.sim_Exchange_code : Built (@TreeColors.Exchange.code) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := (Built.sim_Desk_depth.localize h1.plus).call h2
    let h11 := ((Built.cmdIndex.localize h1.plus).call h2).call ((Built.sim_Desk_pool.localize h1.plus).call h5)
    exact Live.close (h1.lam (((Built.sim_Alphabet_pair.localize h1.plus).call h5).call h11))
  decide

theorem Built.sim_Exchange_address : Built (@TreeColors.Exchange.address) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h12 := (Built.sim_Exchange_code.localize h3.plus).call ((h1.here).down h3)
    let h14 := ((Built.sim_Alphabet_pair.localize h3.plus).call h12).call (h3.here)
    let h16 := (Built.add.localize h3.plus).call (((Built.mul.localize h3.plus).call (Live.nat 2 h3.plus)).call h14)
    exact Live.close (h1.lam (h3.lam (h16.call (Live.nat 1 h3.plus))))
  decide

theorem Built.sim_Exchange_hub : Built (@TreeColors.Exchange.hub) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := h2.arr (((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2).arr h2)
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h12 := Area.nat.localize h9.plus
    let h14 := (Area.sim_Desk_Cmd.localize h9.plus).arr (h12.arr h12)
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.here
    let h20 := Live.nat 2 h16.plus
    let h22 := Live.nat 0 h16.plus
    let h23 := (((Built.mod.localize h16.plus).call h17).call h20).is h22
    let h26 := (((h6.here).down h9).down h14).down h16
    let h28 := ((h9.here).down h14).down h16
    let h30 := (h14.here).down h16
    let h32 := ((h26.call h28).call h30).call h17
    let h39 := Area.sim_Desk_Cmd.localize h16.plus
    let h41 := Area.nat.localize h39.plus
    let h42 := h41.here
    let h44 := (h39.here).down h41
    let h48 := (h17.down h39).down h41
    let h49 := (((Built.sim_Exchange_address.localize h41.plus).call h44).call h42).is h48
    let h56 := (h30.down h39).down h41
    let h60 := (h56.call h44).call h42
    let h62 := h49.imp ((((((h26.down h39).down h41).call ((h28.down h39).down h41)).call h56).call h48).is h60)
    let h72 := (h39.every (h41.every h62)).and ((h23.neg).imp ((h39.every (h41.every (h49.neg))).imp (h32.is h22)))
    let h74 := h16.every ((h23.imp (h32.is (h28.call (((Built.div.localize h16.plus).call h17).call h20)))).and h72)
    refine Live.close (Live.solve (h6.lam (h9.every (h14.every h74))) ?_)
    intro _ g
    dsimp only
    constructor
    · intro h
      funext f u i
      by_cases p : i%2=0
      · rw [TreeColors.Exchange.hub,ite_eq_left p]
        exact ((h f u i).1 p).symm
      by_cases q : ∃ a : TreeColors.Desk.Cmd × Nat, TreeColors.Exchange.address a.1 a.2 = i
      · obtain ⟨⟨x,j⟩,rfl⟩ := q
        exact (TreeColors.Exchange.lookup f u x j).trans ((h f u _).2.1 x j rfl).symm
      rw [TreeColors.Exchange.hub,ite_eq_right p,dite_eq_right q]
      exact ((h f u i).2.2 p (fun x j e => q ⟨(x,j),e⟩)).symm
    rintro rfl f u i
    refine ⟨fun p => ?_,fun x j e => ?_,fun p q => ?_⟩
    · rw [TreeColors.Exchange.hub,ite_eq_left p]
    · subst i;exact TreeColors.Exchange.lookup f u x j
    rw [TreeColors.Exchange.hub,ite_eq_right p,dite_eq_right]
    rintro ⟨⟨x,j⟩,e⟩
    exact q x j e
  decide

theorem Built.sim_Infill_gap : Built (@TreeColors.Infill.gap) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h11 := Built.less.localize h9.plus
    let h13 := h11.call (Live.nat 0 h9.plus)
    let h15 := ((h5.here).down h7).down h9
    let h17 := Built.upto.localize h9.plus
    let h22 := ((((h1.here).down h3).down h5).down h7).down h9
    let h27 := Built.mul.localize h9.plus
    let h36 := (h27.call h15).call ((h7.here).down h9)
    let h37 := (h11.call ((h27.call ((((h3.here).down h5).down h7).down h9)).call h10)).call h36
    let h40 := ((h17.call h15).call h22).and ((h13.call h10).and (((h17.call h10).call h22).and h37))
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam (h9.lam ((h13.call h15).and h40))))))
  decide

theorem Built.sim_Infill_fits : Built (@TreeColors.Infill.fits) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h13 := Built.less.localize h11.plus
    let h17 := Built.mul.localize h11.plus
    let h31 := (h9.here).down h11
    let h32 := (h17.call (((((h3.here).down h5).down h7).down h9).down h11)).call h31
    let h33 := (h13.call ((h17.call ((((((h1.here).down h3).down h5).down h7).down h9).down h11)).call h12)).call h32
    let h43 := (h17.call ((((h5.here).down h7).down h9).down h11)).call h12
    let h45 := h33.and ((h13.call ((h17.call (((h7.here).down h9).down h11)).call h31)).call h43)
    let h51 := h3.lam (h5.lam (h7.lam (h9.lam (h11.lam (((h13.call (Live.nat 0 h11.plus)).call h12).and h45)))))
    exact Live.close (h1.lam h51)
  decide

theorem Built.sim_Infill_coversAll : Built (@TreeColors.Infill.coversAll) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h18 := (((((h1.here).down h3).down h5).down h7).down h9).down h11
    let h22 := (((h5.here).down h7).down h9).down h11
    let h25 := ((h7.here).down h9).down h11
    let h27 := (h9.here).down h11
    let h30 := Area.nat.localize h11.plus
    let h32 := Area.nat.localize h30.plus
    let h33 := h32.here
    let h41 := ((((((h3.here).down h5).down h7).down h9).down h11).down h30).down h32
    let h48 := (h25.down h30).down h32
    let h51 := (h27.down h30).down h32
    let h52 := (((Built.sim_Infill_fits.localize h32.plus).call ((h22.down h30).down h32)).call h48).call h51
    let h58 := ((h52.call ((h12.down h30).down h32)).call ((h30.here).down h32)).call h33
    let h61 := h30.any (h32.any ((((Built.upto.localize h32.plus).call h33).call h41).and h58))
    let h62 := ((((((Built.sim_Infill_gap.localize h11.plus).call h18).call h22).call h25).call h27).call h12).imp h61
    exact Live.close (h1.lam (h3.lam (h5.every (h7.every (h9.every (h11.every h62))))))
  decide

theorem Built.sim_Infill_enough : Built (@TreeColors.Infill.enough) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h23 := (h17.call h9).imp (((Built.sim_Infill_coversAll.localize h8.plus).call h9).call ((h6.here).down h8))
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every h23))))
  decide

theorem Built.sim_Infill_price : Built (@TreeColors.Infill.price) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Infill_enough.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Levels_calls : Built (@TreeColors.Levels.calls) (10000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h7 := (h2.arr h2).arr (h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2))
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.arr h13
    let h15 := h14.here
    let h22 := ((((h7.here).down h11).down h14).call ((h11.here).down h14)).call h15
    exact Live.close (h7.lam (h11.lam (h14.lam (((Built.sim_Exchange_hub.localize h14.plus).call h15).call h22))))
  decide

theorem Built.sim_Levels_seasons : Built (@TreeColors.Levels.seasons) (100000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h7 := (h2.arr h2).arr (h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2))
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.arr h13
    let h16 := Area.nat.localize h14.plus
    let h20 := ((h11.here).down h14).down h16
    let h26 := ((Built.sim_Levels_calls.localize h16.plus).call ((((h7.here).down h11).down h14).down h16)).call h20
    let h31 := (Built.add.localize h16.plus).call ((h20.call (h26.call ((h14.here).down h16))).call (h16.here))
    exact Live.close (h7.lam (h11.lam (h14.lam (h16.lam (h31.call (Live.nat 1 h16.plus))))))
  decide

theorem Built.sim_Levels_react : Built (@TreeColors.Levels.react) (1000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h7 := (h2.arr h2).arr (h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2))
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h12 := h11.arr h11
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.arr h14
    let h16 := h15.arr h15
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.arr h18
    let h21 := Area.nat.localize h19.plus
    let h22 := h21.here
    let h23 := Area.nat.localize h21.plus
    let h30 := ((h16.here).down h19).down h21
    let h32 := (Live.sim_repeatOp (h23.arr h23)).call (((((h12.here).down h16).down h19).down h21).call h30)
    let h38 := (Built.sim_Levels_seasons.localize h21.plus).call (((((h7.here).down h12).down h16).down h19).down h21)
    let h40 := (h19.here).down h21
    let h48 := h16.lam (h19.lam (h21.lam (((h32.call (((h38.call h30).call h40).call h22)).call h40).call h22)))
    exact Live.close (h7.lam (h12.lam h48))
  decide

theorem Built.sim_Levels_agenda : Built (@TreeColors.Levels.agenda) (10000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h5 := h4.arr h4
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h9 := h8.arr h8
    let h10 := h9.arr h9
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.arr h12
    let h14 := h13.arr h13
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.arr h16
    let h19 := Area.sim_Desk_Cmd.localize h17.plus
    let h22 := (h17.here).down h19
    let h27 := ((((h5.here).down h10).down h14).down h17).down h19
    let h32 := (((h10.here).down h14).down h17).down h19
    let h33 := ((((Built.sim_Levels_planned.localize h19.plus).call h22).call h27).call (h19.here)).call h32
    exact Live.close (h5.lam (h10.lam (h14.lam (h17.lam (h19.lam ((h33.call (((h14.here).down h17).down h19)).call h22))))))
  decide

theorem Built.sim_Levels_mobilize : Built (@TreeColors.Levels.mobilize) (100000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h5 := h4.arr h4
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h9 := h8.arr h8
    let h10 := h9.arr h9
    let h11 := h10.here
    let h14 := (h5.here).down h10
    let h16 := ((Built.sim_Levels_agenda.localize h10.plus).call h14).call h11
    exact Live.close (h5.lam (h10.lam (((Built.sim_Levels_react.localize h10.plus).call h16).call (h14.call h11))))
  decide

theorem Built.sim_Levels_engine86 : Built (@TreeColors.Levels.engine86) (1000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine85.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_mobilize.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control86 : Built (@TreeColors.Levels.control86) (10000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control85.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine86.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Infill_run : Built (@TreeColors.Infill.run) (10000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Infill_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Slots_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control86.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_eightySixthEntry : Built (@TreeColors.eightySixthEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightyFifthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Infill_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 808 in
theorem victory86 : 2^TreeColors.eightySixthEntry < capacitor :=
  affordable Built.sim_eightySixthEntry (q:=404) (by decide) (by decide)

end
end Kinetic
