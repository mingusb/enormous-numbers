import KineticAlphabet

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_Agree {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Agree (A i)) (100000*u0 + 100000) := by
  apply Live.bump
  · let h1 := Area.nat.localize e
    let h4 := zA.down h1
    let h5 := (Area.nat.localize h1.plus).arr h4
    let h9 := (Area.nat.localize h5.plus).arr (h4.down h5)
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h24 := ((((h5.here).down h9).down h11).call h12).is (((h9.here).down h11).call h12)
    let h25 := (((Built.less.localize h11.plus).call h12).call ((((h1.here).down h5).down h9).down h11)).imp h24
    exact (h1.lam (h5.lam (h9.lam (h11.every h25))))
  omega

theorem Built.sim_Query_Blank : Built (@TreeColors.Query.Blank) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    exact Live.close (h1.lam (Built.b0.localize h1.plus))
  decide

theorem Built.sim_Query_Uniform : Built (@TreeColors.Query.Uniform) (100000000000) := by
  apply Built.grow
  · let h2 := Area.bool.localize (fun _ : Unit => digit 0)
    let h4 := ((Area.nat.localize (fun _ : Unit => digit 0)).arr h2).arr h2
    let h6 := Area.nat.localize h4.plus
    let h10 := (Area.nat.localize h6.plus).arr (Area.bool.localize h6.plus)
    let h14 := (Area.nat.localize h10.plus).arr (Area.bool.localize h10.plus)
    let h15 := h14.here
    let h21 := (h10.here).down h14
    let h22 := ((Live.sim_Agree (Area.bool.localize h14.plus)).call (((h6.here).down h10).down h14)).call h21
    let h26 := (((h4.here).down h6).down h10).down h14
    exact Live.close (h4.lam (h6.lam (h10.every (h14.every ((h22.call h15).imp ((h26.call h21).is (h26.call h15)))))))
  decide

theorem Built.sim_Suite_Allowed : Built (@TreeColors.Suite.Allowed) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.bool.localize h1.plus
    let h6 := ((Area.nat.localize h1.plus).arr h4).arr h4
    let h8 := Area.sim_Scan_Box.localize h6.plus
    let h9 := h8.here
    let h12 := ((h1.here).down h6).down h8
    let h19 := (((Built.sim_Scan_Computes.localize h8.plus).call h12).call h9).call ((h6.here).down h8)
    exact Live.close (h1.lam (h6.lam (h8.any ((((Built.sim_Scan_Size.localize h8.plus).call h12).call h9).and h19))))
  decide

theorem Built.sim_Suite_EnoughBits : Built (@TreeColors.Suite.EnoughBits) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := Area.bool.localize h3.plus
    let h8 := ((Area.nat.localize h3.plus).arr h6).arr h6
    let h9 := h8.here
    let h18 := ((Built.sim_Query_Uniform.localize h8.plus).call h9).call ((h3.here).down h8)
    let h19 := (((Built.sim_Suite_Allowed.localize h8.plus).call (((h1.here).down h3).down h8)).call h9).imp h18
    exact Live.close (h1.lam (h3.lam (h8.every h19)))
  decide

theorem Built.sim_Suite_horizon : Built (@TreeColors.Suite.horizon) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Built.mini.localize h1.plus).call ((Built.sim_Suite_EnoughBits.localize h1.plus).call (h1.here))
    exact Live.close (h1.lam h6)
  decide

theorem Built.sim_Suite_front : Built (@TreeColors.Suite.front) (10000000) := by
  apply Built.grow
  · let h1 := Area.bool.localize (fun _ : Unit => digit 0)
    let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h1
    let h5 := h1.arr (h3.arr h3)
    let h7 := Area.bool.localize h5.plus
    let h11 := (Area.nat.localize h7.plus).arr (Area.bool.localize h7.plus)
    let h12 := h11.here
    let h14 := ((h5.here).down h7).down h11
    let h15 := (h7.here).down h11
    let h23 := Area.nat.localize h11.plus
    let h24 := h23.here
    let h28 := h12.down h23
    let h34 := h23.every (((((h14.down h23).call (h15.down h23)).call h28).call (h24.succ)).is (h28.call h24))
    let h36 := h7.every (h11.every h34)
    let h38 := h5.lam ((h7.every (h11.every ((((h14.call h15).call h12).call (Live.nat 0 h11.plus)).is h15))).and h36)
    refine Live.close (Live.solve h38 ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 m
      induction m with
      | zero => rw [TreeColors.Suite.front.eq_1,t0]
      | succ m ih => rw [TreeColors.Suite.front.eq_2,t1]
    rintro rfl
    exact ⟨@TreeColors.Suite.front.eq_1,@TreeColors.Suite.front.eq_2⟩
  decide

theorem Built.sim_Suite_inputs : Built (@TreeColors.Suite.inputs) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := h1.arr ((h1.arr (Area.bool.localize (fun _ : Unit => digit 0))).list)
    let h6 := h5.here
    let h9 := Area.nat.localize h5.plus
    let h11 := h9.arr (Area.bool.localize h5.plus)
    let h16 := ((Live.cons h11).call (Built.sim_Query_Blank.localize h5.plus)).call (Live.nil h11)
    let h18 := h9.here
    let h19 := h6.down h9
    let h24 := (Area.nat.localize h9.plus).arr (Area.bool.localize h9.plus)
    let h26 := Live.map h24 h24
    let h27 := Built.sim_Suite_front.localize h9.plus
    let h31 := h19.call h18
    let h37 := (h26.call (h27.call (Built.b1.localize h9.plus))).call h31
    let h38 := ((Live.append h24).call ((h26.call (h27.call (Built.b0.localize h9.plus))).call h31)).call h37
    refine Live.close (Live.solve (h5.lam (((h6.call (Live.nat 0 h5.plus)).is h16).and (h9.every ((h19.call (h18.succ)).is h38)))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Suite.inputs.eq_1,t0]
      | succ m ih => rw [TreeColors.Suite.inputs.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Suite.inputs.eq_1,@TreeColors.Suite.inputs.eq_2⟩
  decide

theorem Live.sim_Lot_sum {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Lot.sum (A i)) (1000000000*u0 + 1000000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h3 := zA.down h1
    let h5 := h3.arr (Area.nat.localize h1.plus)
    let h13 := ((Live.map (h3.down h5) (Area.nat.localize h5.plus)).call (h5.here)).call ((h1.here).down h5)
    exact (h1.lam (h5.lam ((Built.sum.localize h5.plus).call h13)))
  omega

theorem Live.sim_Lot_mass {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Lot.mass (A i)) (100000000000*u0 + 100000000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h2 := Area.nat.localize e
    let h7 := h1.arr (h2.arr ((h1.arr (Area.prop.localize e)).arr h2))
    let h9 := zA.down h7
    let h10 := h9.list
    let h12 := h9.down h10
    let h15 := (h12.list).arr (Area.prop.localize h10.plus)
    let h16 := h15.here
    let h18 := ((h7.here).down h10).down h15
    let h19 := (h10.here).down h15
    let h21 := Live.nat 0 h15.plus
    let h24 := h12.down h15
    let h29 := (((h18.call h19).call h21).call h16).is ((h16.call (Live.nil h24)).ite (Live.nat 1 h15.plus) h21)
    let h32 := Area.nat.localize h15.plus
    let h33 := h32.here
    let h34 := h18.down h32
    let h35 := h19.down h32
    let h39 := h16.down h32
    let h41 := h24.down h32
    let h50 := h41.down h41
    let h51 := h50.list
    let h59 := ((Live.cons (h50.down h51)).call ((h41.here).down h51)).call (h51.here)
    let h61 := h51.lam (((h39.down h41).down h51).call h59)
    let h63 := h41.lam ((((h34.down h41).call (h35.down h41)).call (h33.down h41)).call h61)
    let h66 := h32.every ((((h34.call h35).call (h33.succ)).call h39).is (((Live.sim_Lot_sum h41).call h35).call h63))
    refine Live.solve (h7.lam ((h10.every (h15.every h29)).and (h10.every (h15.every h66)))) ?_
    intro i f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m a2
      induction m generalizing a2 with
      | zero => rw [TreeColors.Lot.mass.eq_1,t0]
      | succ m ih => rw [TreeColors.Lot.mass.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Lot.mass.eq_1 (A i),@TreeColors.Lot.mass.eq_2 (A i)⟩
  omega

theorem Built.sim_Suite_Bad : Built (@TreeColors.Suite.Bad) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := ((Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)).list
    let h9 := Area.bool.localize h6.plus
    let h11 := ((Area.nat.localize h6.plus).arr h9).arr h9
    let h14 := Area.bool.localize h11.plus
    let h16 := ((Area.nat.localize h11.plus).arr h14).arr h14
    let h17 := h16.here
    let h22 := (Built.sim_Suite_Allowed.localize h16.plus).call ((((h1.here).down h6).down h11).down h16)
    let h23 := (h11.here).down h16
    let h30 := (Area.nat.localize h16.plus).arr (Area.bool.localize h16.plus)
    let h31 := h30.here
    let h38 := (((h6.here).down h11).down h16).down h30
    let h40 := ((Live.mem ((Area.nat.localize h30.plus).arr (Area.bool.localize h30.plus))).call h38).call h31
    let h48 := ((h23.is h17).neg).and (h30.every (h40.imp (((h23.down h30).call h31).is ((h17.down h30).call h31))))
    exact Live.close (h1.lam (h6.lam (h11.any (h16.any ((h22.call h23).and ((h22.call h17).and h48))))))
  decide

theorem Built.sim_Suite_Enough : Built (@TreeColors.Suite.Enough) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.here
    let h11 := (Area.nat.localize h3.plus).arr (Area.bool.localize h3.plus)
    let h15 := (h1.here).down h3
    let h17 := (Built.sim_Suite_inputs.localize h3.plus).call ((Built.sim_Suite_horizon.localize h3.plus).call h15)
    let h22 := (((Live.sim_Lot_mass h11).call h17).call h4).call ((Built.sim_Suite_Bad.localize h3.plus).call h15)
    let h24 := (Built.upto.localize h3.plus).call (((Built.mul.localize h3.plus).call (Live.nat 2 h3.plus)).call h22)
    let h32 := h1.lam (h3.lam (h24.call (((Built.power.localize h3.plus).call ((Live.length h11).call h17)).call h4)))
    exact Live.close h32
  decide

theorem Built.sim_Suite_needed : Built (@TreeColors.Suite.needed) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call ((Built.sim_Suite_Enough.localize h1.plus).call (h1.here))))
  decide

theorem Built.sim_nineteenthEntry : Built (@TreeColors.nineteenthEntry) (10000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eighteenthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Suite_needed.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory19 : 2^TreeColors.nineteenthEntry < capacitor :=
  affordable Built.sim_nineteenthEntry (q:=136) (by decide) (by decide)

end
end Kinetic
