import KineticDecisions

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_repeatOp {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.repeatOp (A i)) (500*u0+10000) := by
  apply Live.bump
  · let h1 := zA.arr zA
    let h4 := h1.arr ((Area.nat.localize e).arr h1)
    let h6 := zA.down h4
    let h7 := h6.arr h6
    let h9 := h6.down h7
    let h10 := h9.here
    let h12 := ((h4.here).down h7).down h9
    let h13 := (h7.here).down h9
    let h21 := Area.nat.localize h9.plus
    let h22 := h21.here
    let h24 := h13.down h21
    let h25 := (h12.down h21).call h24
    let h28 := h10.down h21
    let h35 := h9.every (h21.every (((h25.call (h22.succ)).call h28).is (h24.call ((h25.call h22).call h28))))
    let h37 := (h7.every (h9.every ((((h12.call h13).call (Live.nat 0 h9.plus)).call h10).is h10))).and (h7.every h35)
    refine Live.solve (h4.lam h37) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨z,s⟩
      funext u n a
      induction n with
      | zero => exact (z _ _).symm
      | succ n ih => rw [TreeColors.repeatOp,s,ih]
    rintro rfl
    exact ⟨@TreeColors.repeatOp.eq_1 (A i),@TreeColors.repeatOp.eq_2 (A i)⟩
  omega

theorem Built.sim_Hydra_spawn : Built (@TreeColors.Hydra.spawn) (10000000000000) := by
  apply Built.grow
  · let h2 := Area.sim_Hydra_Head.localize (fun _ : Unit => digit 0)
    let h5 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (h2.arr (h2.list))
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h9 := (h5.here).down h7
    let h13 := Area.sim_Hydra_Head.localize h7.plus
    let h17 := h13.here
    let h19 := h8.down h13
    let h29 := ((Built.add.localize h13.plus).call h19).call (Live.nat 1 h13.plus)
    let h31 := ((Live.replicate (Area.sim_Hydra_Head.localize h13.plus)).call h29).call h17
    let h32 := (((h9.down h13).call h19).call ((Built.sim_Hydra_Head_grow.localize h13.plus).call h17)).is h31
    let h36 := (Area.nat.localize h7.plus).arr h13
    let h37 := h36.here
    let h39 := h8.down h36
    let h44 := Area.sim_Hydra_Head.localize h36.plus
    let h49 := ((Live.cons h44).call (h37.call h39)).call (Live.nil h44)
    let h50 := (((h9.down h36).call h39).call ((Built.sim_Hydra_Head_fan.localize h36.plus).call h37)).is h49
    let h53 := (h7.every (h13.every h32)).and (h7.every (h36.every h50))
    let h54 := (h7.every (((h9.call h8).call (Built.sim_Hydra_Head_tip.localize h7.plus)).is (Live.nil h13))).and h53
    refine Live.close (Live.solve (h5.lam h54) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨z,s,t⟩
      funext a h
      cases h with
      | tip => exact (z _).symm
      | grow h => exact (s _ _).symm
      | fan g => exact (t _ _).symm
    rintro rfl
    exact ⟨@TreeColors.Hydra.spawn.eq_1,@TreeColors.Hydra.spawn.eq_2,@TreeColors.Hydra.spawn.eq_3⟩
  decide

theorem Built.sim_Hydra_Move : Built (@TreeColors.Hydra.Move) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.sim_Hydra_Head.localize h1.plus).list
    let h7 := (Area.sim_Hydra_Head.localize h4.plus).list
    let h10 := (Area.sim_Hydra_Head.localize h7.plus).list
    let h13 := h10.arr (h10.arr (Area.prop.localize h7.plus))
    let h14 := h13.here
    let h15 := Area.sim_Hydra_Head.localize h13.plus
    let h18 := (Area.sim_Hydra_Head.localize h15.plus).list
    let h19 := h18.here
    let h21 := (h14.down h15).down h18
    let h22 := Area.sim_Hydra_Head.localize h18.plus
    let h24 := (h15.here).down h18
    let h34 := (((((h1.here).down h4).down h7).down h13).down h15).down h18
    let h38 := ((Live.append h22).call (((Built.sim_Hydra_spawn.localize h18.plus).call h34).call h24)).call h19
    let h42 := h22.list
    let h43 := h42.here
    let h44 := h21.down h42
    let h45 := h19.down h42
    let h51 := (Live.cons (Area.sim_Hydra_Head.localize h42.plus)).call (h24.down h42)
    let h58 := h18.every (h42.every (((h44.call h45).call h43).imp ((h44.call (h51.call h45)).call (h51.call h43))))
    let h65 := (h15.every h58).imp ((h14.call (((h4.here).down h7).down h13)).call ((h7.here).down h13))
    let h67 := h13.every ((h15.every (h18.every ((h21.call (((Live.cons h22).call h24).call h19)).call h38))).imp h65)
    refine Live.close (Live.congr (h1.lam (h4.lam (h7.lam h67))) ?_)
    intro _
    funext b0 b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Hydra.Move b0) (@TreeColors.Hydra.Move.cut b0) (@TreeColors.Hydra.Move.pass b0)
    intro m r h0 h1
    induction m with
    | @cut x0 x1 => exact h0 x0 x1
    | @pass x0 x1 x2 _x3 ih0 => exact h1 x0 x1 x2 ih0
  decide

theorem Built.sim_Hydra_Battle : Built (@TreeColors.Hydra.Battle) (1000000000000000) := by
  apply Built.grow
  · let h2 := (Area.sim_Hydra_Head.localize (fun _ : Unit => digit 0)).list
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h10 := Area.nat.localize h6.plus
    let h14 := ((Area.sim_Hydra_Head.localize h6.plus).list).arr (h10.arr (h10.arr (Area.prop.localize h6.plus)))
    let h15 := h14.here
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.here
    let h23 := (((h15.down h16).call (Live.nil (Area.sim_Hydra_Head.localize h16.plus))).call h17).call h17
    let h26 := (Area.sim_Hydra_Head.localize h14.plus).list
    let h29 := (Area.sim_Hydra_Head.localize h26.plus).list
    let h31 := Area.nat.localize h29.plus
    let h33 := Area.nat.localize h31.plus
    let h34 := h33.here
    let h36 := (h31.here).down h33
    let h40 := (((h26.here).down h29).down h31).down h33
    let h43 := ((h29.here).down h31).down h33
    let h48 := (((h15.down h26).down h29).down h31).down h33
    let h55 := ((h48.call h43).call (((Built.add.localize h33.plus).call h36).call (Live.nat 1 h33.plus))).call h34
    let h59 := h55.imp (((h48.call h40).call h36).call h34)
    let h61 := h33.every (((((Built.sim_Hydra_Move.localize h33.plus).call h36).call h40).call h43).imp h59)
    let h72 := (h6.here).down h14
    let h73 := ((h15.call ((((h2.here).down h4).down h6).down h14)).call (((h4.here).down h6).down h14)).call h72
    let h78 := h4.lam (h6.lam (h14.every ((h16.every h23).imp ((h26.every (h29.every (h31.every h61))).imp h73))))
    refine Live.close (Live.congr (h2.lam h78) ?_)
    intro _
    funext b0 b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Hydra.Battle) (@TreeColors.Hydra.Battle.done) (@TreeColors.Hydra.Battle.step)
    intro m r h0 h1
    induction m with
    | @done x0 => exact h0 x0
    | @step x0 x1 x2 x3 x4 _x5 ih0 => exact h1 x0 x1 x2 x3 x4 ih0
  decide

theorem Built.sim_Hydra_lift : Built (@TreeColors.Hydra.lift) (100000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Hydra_Head.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h8 := (h4.call (Built.sim_Hydra_Head_tip.localize h3.plus)).is (Built.sim_Hydra_Head_grow.localize h3.plus)
    let h9 := Area.sim_Hydra_Head.localize h3.plus
    let h10 := h9.here
    let h11 := h4.down h9
    let h15 := Area.sim_Hydra_Head.localize h9.plus
    let h18 := Area.nat.localize h15.plus
    let h26 := ((h11.down h15).down h18).call ((h10.down h15).down h18)
    let h31 := ((Built.add.localize h18.plus).call (h18.here)).call (Live.nat 1 h18.plus)
    let h33 := (h15.here).down h18
    let h35 := h18.lam ((((Live.sim_repeatOp (Area.sim_Hydra_Head.localize h18.plus)).call h26).call h31).call h33)
    let h37 := h15.lam ((Built.sim_Hydra_Head_fan.localize h15.plus).call h35)
    let h41 := (Area.nat.localize h3.plus).arr h9
    let h42 := h41.here
    let h43 := h4.down h41
    let h47 := Area.sim_Hydra_Head.localize h41.plus
    let h50 := Area.nat.localize h47.plus
    let h59 := (((h43.down h47).down h50).call (((h42.down h47).down h50).call (h50.here))).call ((h47.here).down h50)
    let h62 := h47.lam ((Built.sim_Hydra_Head_fan.localize h47.plus).call (h50.lam h59))
    let h64 := h41.every ((h43.call ((Built.sim_Hydra_Head_fan.localize h41.plus).call h42)).is h62)
    let h66 := h8.and ((h9.every ((h11.call ((Built.sim_Hydra_Head_grow.localize h9.plus).call h10)).is h37)).and h64)
    refine Live.close (Live.solve (h3.lam h66) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨z,s,t⟩
      funext h
      induction h with
      | tip => exact z.symm
      | grow h ih => rw [TreeColors.Hydra.lift,s,ih]
      | fan g ih => rw [TreeColors.Hydra.lift,t];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Hydra.lift.eq_1,@TreeColors.Hydra.lift.eq_2,@TreeColors.Hydra.lift.eq_3⟩
  decide

theorem Built.sim_Hydra_crown : Built (@TreeColors.Hydra.crown) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Hydra_Head.localize h1.plus
    let h8 := Built.sim_Hydra_Head_tip.localize h3.plus
    let h11 := (Live.sim_repeatOp h3).call (h3.lam (((Built.sim_Hydra_lift.localize h3.plus).call (h3.here)).call h8))
    exact Live.close (h1.lam ((h11.call (h1.here)).call (Built.sim_Hydra_Head_tip.localize h1.plus)))
  decide

theorem Built.sim_Hydra_summit : Built (@TreeColors.Hydra.summit) (10000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Hydra_crown.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Hydra_Head_fan.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Hydra_run : Built (@TreeColors.Hydra.run) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := Area.nat.localize h1.plus
    let h10 := h2.down h5
    let h12 := Built.sim_Hydra_summit.localize h5.plus
    let h13 := ((Live.replicate (Area.sim_Hydra_Head.localize h5.plus)).call h10).call h12
    let h17 := h5.lam ((((Built.sim_Hydra_Battle.localize h5.plus).call h13).call h10).call (h5.here))
    exact Live.close (h1.lam (((Built.sub.localize h1.plus).call ((Built.peak.localize h1.plus).call h17)).call h2))
  decide

theorem Built.sim_tenthEntry : Built (@TreeColors.tenthEntry) (100000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_ninthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Hydra_run.localize (fun _ : Unit => digit 0)).call h2)
  decide


theorem hydraCheck : 2^TreeColors.tenthEntry < capacitor :=
  affordable Built.sim_tenthEntry (q:=100) (by decide) (by decide)

end
end Kinetic
