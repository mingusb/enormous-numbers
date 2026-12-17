import KineticGarden

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Ramsey_chunk : Built (@TreeColors.Ramsey.chunk) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := h1.arr ((h1.arr h1).arr (h1.list))
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h9 := h8.here
    let h10 := (h5.here).down h8
    let h14 := Area.nat.localize h8.plus
    let h18 := h14.here
    let h19 := h10.down h14
    let h22 := h9.down h14
    let h24 := Area.nat.localize h14.plus
    let h36 := (h22.down h24).call (((Built.add.localize h24.plus).call (h24.here)).call (Live.nat 1 h24.plus))
    let h39 := ((Live.cons h24).call (h22.call (Live.nat 0 h14.plus))).call ((h19.call h18).call (h24.lam h36))
    let h42 := h8.every (h14.every (((h19.call (h18.succ)).call h22).is h39))
    refine Live.close (Live.solve (h5.lam ((h8.every (((h10.call (Live.nat 0 h8.plus)).call h9).is (Live.nil h14))).and h42)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m a1
      induction m generalizing a1 with
      | zero => rw [TreeColors.Ramsey.chunk.eq_1,t0]
      | succ m ih => rw [TreeColors.Ramsey.chunk.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Ramsey.chunk.eq_1,@TreeColors.Ramsey.chunk.eq_2⟩
  decide

theorem Built.sim_Increases : Built (@TreeColors.Increases) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h8 := Built.lt.localize h6.plus
    let h9 := (h4.here).down h6
    let h13 := ((h2.here).down h4).down h6
    let h21 := h2.lam (h4.every (h6.every (((h8.call h9).call h7).imp ((h8.call (h13.call h9)).call (h13.call h7)))))
    exact Live.close h21
  decide

theorem Built.sim_Ramsey_demand : Built (@TreeColors.Ramsey.demand) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h8 := Built.add.localize h6.plus
    let h16 := (h3.here).down h6
    let h17 := (h8.call ((h8.call (((h1.here).down h3).down h6)).call ((h6.here).call (Live.nat 0 h6.plus)))).call h16
    exact Live.close (h1.lam (h3.lam (h6.lam h17)))
  decide

theorem Built.sim_Ramsey_Large : Built (@TreeColors.Ramsey.Large) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.list).arr h7
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.arr h11
    let h13 := h12.here
    let h22 := ((((h1.here).down h3).down h5).down h9).down h12
    let h26 := (((h3.here).down h5).down h9).down h12
    let h28 := (((Built.sim_Ramsey_demand.localize h12.plus).call h22).call h26).call h13
    let h32 := h13.call (((Built.sub.localize h12.plus).call h28).call (Live.nat 1 h12.plus))
    let h37 := Area.nat.localize h12.plus
    let h39 := Area.nat.localize h37.plus
    let h40 := h39.arr h39
    let h41 := h40.here
    let h47 := (h26.down h37).down h40
    let h51 := h41.call (((Built.sub.localize h40.plus).call h47).call (Live.nat 1 h40.plus))
    let h59 := (h13.down h37).down h40
    let h60 := (((Built.sim_Ramsey_demand.localize h40.plus).call ((h22.down h37).down h40)).call h47).call h59
    let h67 := Area.nat.localize h40.plus
    let h73 := h67.lam ((h59.down h67).call ((h41.down h67).call (h67.here)))
    let h74 := ((Built.sim_Ramsey_chunk.localize h40.plus).call h47).call h73
    let h77 := (((((h9.here).down h12).down h37).down h40).call h74).is ((h37.here).down h40)
    let h78 := (((Built.lt.localize h40.plus).call h51).call h60).imp h77
    let h81 := h37.any (h40.every (((Built.sim_Increases.localize h40.plus).call h41).imp h78))
    let h82 := (((Built.lt.localize h12.plus).call h32).call (((h5.here).down h9).down h12)).and h81
    let h87 := h3.lam (h5.lam (h9.lam (h12.any (((Built.sim_Increases.localize h12.plus).call h13).and h82))))
    exact Live.close (h1.lam h87)
  decide

theorem Built.sim_Ramsey_Counter : Built (@TreeColors.Ramsey.Counter) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := (h9.list).arr h9
    let h12 := h11.here
    let h14 := (Area.nat.localize h11.plus).list
    let h22 := (((h5.here).down h7).down h11).down h14
    let h30 := (Built.sim_Ramsey_Large.localize h11.plus).call (((((h1.here).down h3).down h5).down h7).down h11)
    let h38 := (((h30.call ((((h3.here).down h5).down h7).down h11)).call ((h7.here).down h11)).call h12).neg
    let h39 := (h14.every (((Built.lt.localize h14.plus).call ((h12.down h14).call (h14.here))).call h22)).and h38
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam (h11.any h39)))))
  decide

theorem Built.sim_Ramsey_run : Built (@TreeColors.Ramsey.run) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h12 := (h3.here).down h5
    let h13 := ((Built.sim_Ramsey_Counter.localize h5.plus).call (((h1.here).down h3).down h5)).call h12
    exact Live.close (h1.lam (h3.lam (h5.lam ((Built.peak.localize h5.plus).call (h13.call (h5.here))))))
  decide

theorem Built.sim_seventhEntry : Built (@TreeColors.seventhEntry) (100000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((((Built.sim_Ramsey_run.localize (fun _ : Unit => digit 0)).call h2).call h2).call h2)
  decide


theorem ramseyCheck : 2^TreeColors.seventhEntry < capacitor :=
  affordable Built.sim_seventhEntry (q:=80) (by decide) (by decide)

end
end Kinetic
