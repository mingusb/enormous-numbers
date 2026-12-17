import KineticPlans

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_FlatPlan_number : Built (@TreeColors.FlatPlan.number) (10000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (Area.sim_Garden_Plant.localize (fun _ : Unit => digit 0)).arr h2
    let h5 := Area.nat.localize h3.plus
    let h8 := (Area.sim_Garden_Plant.localize h5.plus).list
    let h13 := (h5.here).down h8
    let h15 := ((Built.sim_Garden_Plant_root.localize h8.plus).call h13).call (h8.here)
    refine Live.close (Live.solve (h3.lam (h5.every (h8.every (((((h3.here).down h5).down h8).call h15).is h13)))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro g
      funext t
      cases t with
      | root n l => exact (g n l).symm
    rintro rfl
    exact @TreeColors.FlatPlan.number.eq_1
  decide

theorem Built.sim_FlatPlan_children : Built (@TreeColors.FlatPlan.children) (10000000) := by
  apply Built.grow
  · let h1 := Area.sim_Garden_Plant.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.list)
    let h5 := Area.nat.localize h3.plus
    let h8 := (Area.sim_Garden_Plant.localize h5.plus).list
    let h9 := h8.here
    let h15 := ((Built.sim_Garden_Plant_root.localize h8.plus).call ((h5.here).down h8)).call h9
    refine Live.close (Live.solve (h3.lam (h5.every (h8.every (((((h3.here).down h5).down h8).call h15).is h9)))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro g
      funext t
      cases t with
      | root n l => exact (g n l).symm
    rintro rfl
    exact @TreeColors.FlatPlan.children.eq_1
  decide

theorem Built.sim_FlatPlan_entries : Built (@TreeColors.FlatPlan.entries) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Garden_Plant.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Garden_Plant.localize h1.plus
    let h7 := h3.here
    let h9 := Area.sim_Garden_Plant.localize h3.plus
    let h15 := (((Built.sim_FlatPlan_number.localize h3.plus).call h7).is (Live.nat 1 h3.plus)).decideProp
    let h21 := Live.nat 0 h3.plus
    let h26 := ((Built.sim_Garden_Plant_root.localize h3.plus).call h21).call (Live.nil h9)
    let h27 := (((Live.getList h9).call ((Built.sim_FlatPlan_children.localize h3.plus).call h7)).call h21).call h26
    let h29 := h3.lam (((Live.paired (Area.bool.localize h3.plus) h9).call h15).call h27)
    let h32 := (Built.sim_FlatPlan_children.localize h1.plus).call (h1.here)
    exact Live.close (h1.lam (((Live.map h3 ((Area.bool.localize h1.plus).prod h3)).call h29).call h32))
  decide

theorem Live.sim_Plans_tag {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Plans.tag (A i)) (100000000*u0 + 100000000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h6 := zA.down h3
    let h7 := (Area.bool.localize h3.plus).prod h6
    let h10 := h6.down h7
    let h11 := (Area.bool.localize h7.plus).prod h10
    let h12 := h11.here
    let h13 := Area.bool.localize h11.plus
    let h14 := h10.down h11
    let h15 := Live.fst h13 h14
    let h16 := (h7.here).down h11
    let h22 := Live.snd h13 h14
    let h26 := ((((h3.here).down h7).down h11).call (h22.call h16)).call (h22.call h12)
    exact (h3.lam (h7.lam (h11.lam (((h15.call h16).is (h15.call h12)).and h26))))
  omega

theorem Live.sim_Plans_answer {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Plans.answer (A i)) (1000000000*u0 + 1000000000) := by
  apply Live.bump
  · let h1 := Area.bool.localize e
    let h3 := zA.down h1
    let h6 := h3.arr (h3.arr (Area.prop.localize h1.plus))
    let h11 := h3.down h6
    let h12 := h11.list
    let h14 := h11.down h12
    let h15 := h14.list
    let h17 := h14.down h15
    let h18 := h17.here
    let h19 := h17.down h17
    let h20 := Live.mem h19
    let h21 := (h15.here).down h17
    let h24 := h19.here
    let h26 := Live.mem (h19.down h19)
    let h28 := ((h12.here).down h15).down h17
    let h35 := ((((h6.here).down h12).down h15).down h17).down h19
    let h37 := h18.down h19
    let h40 := h19.any (((h26.call (h28.down h19)).call h24).and ((h35.call h24).call h37))
    let h44 := h12.lam (h15.lam (h17.every (((h20.call h21).call h18).imp h40)))
    let h53 := h19.any (((h26.call (h21.down h19)).call h24).and ((h35.call h37).call h24))
    let h57 := h12.lam (h15.lam (h17.every (((h20.call h28).call h18).imp h53)))
    exact (h1.lam (h6.lam ((((h1.here).down h6).is (Built.b1.localize h6.plus)).ite h44 h57)))
  omega

theorem Built.sim_FlatPlan_ok : Built (@TreeColors.FlatPlan.ok) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.prop.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (h1.arr ((Area.sim_Garden_Plant.localize (fun _ : Unit => digit 0)).arr h3))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.sim_Garden_Plant.localize h8.plus
    let h11 := h10.here
    let h13 := ((h6.here).down h8).down h10
    let h16 := (h8.here).down h10
    let h23 := ((Built.upto.localize h10.plus).call ((Built.sim_FlatPlan_number.localize h10.plus).call h11)).call h16
    let h27 := Area.nat.localize h10.plus
    let h28 := h27.here
    let h29 := h13.down h27
    let h32 := h16.down h27
    let h34 := h11.down h27
    let h37 := (Built.sim_FlatPlan_entries.localize h27.plus).call h34
    let h40 := (Area.bool.localize h27.plus).prod (Area.sim_Garden_Plant.localize h27.plus)
    let h49 := h40.here
    let h50 := Area.bool.localize h40.plus
    let h51 := Area.sim_Garden_Plant.localize h40.plus
    let h57 := (Live.mem (h50.prod h51)).call ((Built.sim_FlatPlan_entries.localize h40.plus).call (h34.down h40))
    let h66 := (((h29.down h40).call (h28.down h40)).call (h32.down h40)).call ((Live.snd h50 h51).call h49)
    let h68 := h40.every ((h57.call h49).imp h66)
    let h69 := (((Built.upto.localize h27.plus).call ((Live.length h40).call h37)).call h32).and h68
    let h72 := h27.every ((((h29.call (h28.succ)).call h32).call h34).is (((h37.is (Live.nil h40)).neg).and h69))
    let h74 := h8.every (h10.every h72)
    let h76 := h6.lam ((h8.every (h10.every ((((h13.call (Live.nat 0 h10.plus)).call h16).call h11).is h23))).and h74)
    refine Live.close (Live.solve h76 ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m a1 a2
      induction m generalizing a1 a2 with
      | zero => rw [TreeColors.FlatPlan.ok.eq_1,t0]
      | succ m ih => rw [TreeColors.FlatPlan.ok.eq_2,t1];simp only [ih];rfl
    rintro rfl
    exact ⟨@TreeColors.FlatPlan.ok.eq_1,@TreeColors.FlatPlan.ok.eq_2⟩
  decide

theorem Built.sim_FlatPlan_related : Built (@TreeColors.FlatPlan.related) (1000000000000000) := by
  apply Built.grow
  · let h3 := Area.sim_Garden_Plant.localize (fun _ : Unit => digit 0)
    let h6 := h3.arr (h3.arr (Area.prop.localize (fun _ : Unit => digit 0)))
    let h7 := (Area.bool.localize (fun _ : Unit => digit 0)).arr h6
    let h8 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h7
    let h10 := Area.bool.localize h8.plus
    let h12 := Area.sim_Garden_Plant.localize h10.plus
    let h14 := Area.sim_Garden_Plant.localize h12.plus
    let h15 := h14.here
    let h18 := (((h8.here).down h10).down h12).down h14
    let h22 := ((h10.here).down h12).down h14
    let h24 := (h12.here).down h14
    let h28 := Built.sim_FlatPlan_number.localize h14.plus
    let h32 := ((Built.upto.localize h14.plus).call (h28.call h24)).call (h28.call h15)
    let h35 := h12.every (h14.every (((((h18.call (Live.nat 0 h14.plus)).call h22).call h24).call h15).is h32))
    let h37 := Area.nat.localize h14.plus
    let h38 := h37.here
    let h39 := h18.down h37
    let h42 := h22.down h37
    let h44 := h24.down h37
    let h46 := h15.down h37
    let h49 := Area.sim_Garden_Plant.localize h37.plus
    let h58 := (Live.sim_Plans_tag h49).call ((h39.call h38).call ((Built.inverse.localize h37.plus).call h42))
    let h60 := Built.sim_FlatPlan_entries.localize h37.plus
    let h61 := h60.call h44
    let h62 := (((Live.sim_Plans_answer ((Area.bool.localize h37.plus).prod h49)).call h42).call h58).call h61
    let h66 := h37.every (((((h39.call (h38.succ)).call h42).call h44).call h46).is (h62.call (h60.call h46)))
    refine Live.close (Live.solve (h8.lam ((h10.every h35).and (h10.every (h12.every (h14.every h66))))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext d
      induction d with
      | zero => funext b x y;exact (u b x y).symm
      | succ d ih => funext b x y;rw [TreeColors.FlatPlan.related.eq_2,v,ih]
    rintro rfl
    exact ⟨@TreeColors.FlatPlan.related.eq_1,@TreeColors.FlatPlan.related.eq_2⟩
  decide

theorem Built.sim_FlatPlan_score : Built (@TreeColors.FlatPlan.score) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h9 := ((Built.add.localize h1.plus).call h2).call (Live.nat 1 h1.plus)
    let h12 := ((Built.sim_FlatPlan_related.localize h1.plus).call h9).call (Built.b1.localize h1.plus)
    let h14 := Area.nat.localize h1.plus
    let h19 := (Built.add.localize h14.plus).call (h2.down h14)
    let h23 := h19.call (h14.here)
    let h25 := h14.lam (((Built.sim_FlatPlan_ok.localize h14.plus).call (h19.call (Live.nat 1 h14.plus))).call h23)
    exact Live.close (h1.lam (((Live.sim_record (Area.sim_Garden_Plant.localize h1.plus)).call h12).call h25))
  decide

theorem Built.sim_Plans_run : Built (@TreeColors.Plans.run) (100000000000000000) := by
  apply Built.grow
  · refine Live.close (Live.congr (Built.sim_FlatPlan_score.localize (fun _ : Unit => digit 0)) ?_)
    intro _;exact TreeColors.FlatPlan.equalRun
  decide

theorem Built.sim_fiftySecondEntry : Built (@TreeColors.fiftySecondEntry) (10000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftyFirstEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Plans_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 536 in
theorem victory52 : 2^TreeColors.fiftySecondEntry < capacitor :=
  affordable Built.sim_fiftySecondEntry (q:=268) (by decide) (by decide)

end
end Kinetic
