import KineticGroups

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Cells_ack : Built (@TreeColors.Cells.ack) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h8 := h7.here
    let h13 := h7.lam (((Built.add.localize h7.plus).call h8).call (Live.nat 1 h7.plus))
    let h15 := h4.down h7
    let h18 := Area.nat.localize h7.plus
    let h28 := Live.nat 1 h18.plus
    let h29 := ((Built.add.localize h18.plus).call (h18.here)).call h28
    let h30 := ((Live.sim_repeatOp (Area.nat.localize h18.plus)).call ((h15.down h18).call (h8.down h18))).call h29
    let h34 := h7.every ((h15.call (h8.succ)).is (h18.lam (h30.call h28)))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is h13).and h34)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Cells.ack.eq_1,t0]
      | succ m ih => rw [TreeColors.Cells.ack.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Cells.ack.eq_1,@TreeColors.Cells.ack.eq_2⟩
  decide

theorem Built.sim_Vectors_finish : Built (@TreeColors.Vectors.finish) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h8 := h7.here
    let h13 := h7.lam (((Built.add.localize h7.plus).call h8).call (Live.nat 1 h7.plus))
    let h15 := h4.down h7
    let h18 := Area.nat.localize h7.plus
    let h19 := h18.here
    let h29 := ((Built.add.localize h18.plus).call h19).call (Live.nat 1 h18.plus)
    let h30 := ((Live.sim_repeatOp (Area.nat.localize h18.plus)).call ((h15.down h18).call (h8.down h18))).call h29
    let h34 := h7.every ((h15.call (h8.succ)).is (h18.lam (h30.call h19)))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is h13).and h34)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Vectors.finish.eq_1,t0]
      | succ m ih => rw [TreeColors.Vectors.finish.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Vectors.finish.eq_1,@TreeColors.Vectors.finish.eq_2⟩
  decide

theorem Built.sim_Dyadic_start : Built (@TreeColors.Dyadic.start) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.here
    let h4 := Live.nat 0 h2.plus
    let h7 := Area.nat.localize h2.plus
    let h8 := h7.here
    let h9 := h3.down h7
    let h12 := Built.add.localize h7.plus
    let h21 := (h12.call h8).call (Live.nat 4 h7.plus)
    let h22 := ((Built.mul.localize h7.plus).call (Live.nat 2 h7.plus)).call h21
    let h25 := (h12.call (h9.call h8)).call (((Built.sim_Cells_ack.localize h7.plus).call h22).call h21)
    refine Live.close (Live.solve (h2.lam (((h3.call h4).is h4).and (h7.every ((h9.call (h8.succ)).is h25)))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Dyadic.start.eq_1,t0]
      | succ m ih => rw [TreeColors.Dyadic.start.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Dyadic.start.eq_1,@TreeColors.Dyadic.start.eq_2⟩
  decide

theorem Built.sim_Dyadic_phase : Built (@TreeColors.Dyadic.phase) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h10 := (h1.here).down h4
    let h11 := ((Built.upto.localize h4.plus).call ((Built.sim_Dyadic_start.localize h4.plus).call (h4.here))).call h10
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam h11)))
  decide

theorem Built.sim_Dyadic_den : Built (@TreeColors.Dyadic.den) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.here
    let h8 := Area.nat.localize h2.plus
    let h9 := h8.here
    let h10 := h3.down h8
    let h20 := Live.nat 3 h8.plus
    let h21 := ((Built.add.localize h8.plus).call ((Built.sim_Dyadic_phase.localize h8.plus).call h9)).call h20
    let h24 := h8.every ((h10.call (h9.succ)).is (((Built.power.localize h8.plus).call (h10.call h9)).call h21))
    refine Live.close (Live.solve (h2.lam (((h3.call (Live.nat 0 h2.plus)).is (Live.nat 16 h2.plus)).and h24)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Dyadic.den.eq_1,t0]
      | succ m ih => rw [TreeColors.Dyadic.den.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Dyadic.den.eq_1,@TreeColors.Dyadic.den.eq_2⟩
  decide

theorem Built.sim_Dyadic_stride : Built (@TreeColors.Dyadic.stride) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h11 := Live.nat 2 h1.plus
    let h12 := ((Built.add.localize h1.plus).call ((Built.sim_Dyadic_phase.localize h1.plus).call h2)).call h11
    let h13 := ((Built.power.localize h1.plus).call ((Built.sim_Dyadic_den.localize h1.plus).call h2)).call h12
    exact Live.close (h1.lam h13)
  decide

theorem Built.sim_Dyadic_num : Built (@TreeColors.Dyadic.num) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.here
    let h8 := Area.nat.localize h2.plus
    let h9 := h8.here
    let h10 := h3.down h8
    let h18 := (Built.sim_Dyadic_stride.localize h8.plus).call h9
    let h20 := (Built.add.localize h8.plus).call (((Built.mul.localize h8.plus).call (h10.call h9)).call h18)
    let h24 := h8.every ((h10.call (h9.succ)).is (h20.call (Live.nat 1 h8.plus)))
    refine Live.close (Live.solve (h2.lam (((h3.call (Live.nat 0 h2.plus)).is (Live.nat 1 h2.plus)).and h24)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Dyadic.num.eq_1,t0]
      | succ m ih => rw [TreeColors.Dyadic.num.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Dyadic.num.eq_1,@TreeColors.Dyadic.num.eq_2⟩
  decide

theorem Built.sim_Dyadic_Inside : Built (@TreeColors.Dyadic.Inside) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h9 := Built.less.localize h7.plus
    let h10 := Built.mul.localize h7.plus
    let h15 := (Built.sim_Dyadic_den.localize h7.plus).call h8
    let h19 := (h5.here).down h7
    let h24 := ((Built.power.localize h7.plus).call h19).call ((((h1.here).down h3).down h5).down h7)
    let h25 := (h10.call ((h10.call (((h3.here).down h5).down h7)).call h15)).call h24
    let h27 := Built.add.localize h7.plus
    let h29 := (Built.sim_Dyadic_num.localize h7.plus).call h8
    let h44 := h9.call ((h10.call ((h10.call ((h27.call h29).call (Live.nat 1 h7.plus))).call h19)).call h24)
    let h47 := h44.call ((h27.call h25).call h15)
    let h48 := ((h9.call h25).call ((h27.call ((h10.call ((h10.call h29).call h19)).call h24)).call h15)).and h47
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam h48))))
  decide

theorem Built.sim_Dyadic_Good : Built (@TreeColors.Dyadic.Good) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.here
    let h9 := Area.nat.localize h3.plus
    let h11 := Area.nat.localize h9.plus
    let h18 := (h9.here).down h11
    let h19 := ((Built.sim_Dyadic_Inside.localize h11.plus).call ((((h1.here).down h3).down h9).down h11)).call h18
    let h25 := h9.any (h11.any ((h19.call ((h4.down h9).down h11)).call (h11.here)))
    exact Live.close (h1.lam (h3.lam ((((Built.upto.localize h3.plus).call (Live.nat 2 h3.plus)).call h4).and h25)))
  decide

theorem Built.sim_Dyadic_least : Built (@TreeColors.Dyadic.least) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call ((Built.sim_Dyadic_Good.localize h1.plus).call (h1.here))))
  decide

theorem Built.sim_thirtyEighthEntry : Built (@TreeColors.thirtyEighthEntry) (100000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtySeventhEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Dyadic_least.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory38 : 2^TreeColors.thirtyEighthEntry < capacitor :=
  affordable Built.sim_thirtyEighthEntry (q:=212) (by decide) (by decide)

end
end Kinetic
