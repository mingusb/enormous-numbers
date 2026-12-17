import KineticSchedules

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Loops_windows : Built (@TreeColors.Loops.windows) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Live.nat 2 h1.plus
    let h10 := ((Built.power.localize h1.plus).call h4).call ((Built.sim_Quotes_cost.localize h1.plus).call (h1.here))
    refine Live.close (Live.congr (h1.lam (((Built.mul.localize h1.plus).call h4).call h10)) ?_)
    intro _;funext n;exact (TreeColors.Loops.sharp (Nat.pow_pos (by decide))).symm
  decide

theorem Built.sim_Queue_allowed : Built (@TreeColors.Queue.allowed) (100000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.prop.localize (fun _ : Unit => digit 0))
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h9 := Built.upto.localize h7.plus
    let h10 := (h5.here).down h7
    let h19 := (Built.add.localize h7.plus).call (((Built.mul.localize h7.plus).call (Live.nat 2 h7.plus)).call h10)
    let h27 := (h10.is h8).or ((((h3.here).down h5).down h7).call h10)
    let h30 := h7.lam (((h9.call h10).call h8).and (((h9.call h8).call (h19.call (Live.nat 1 h7.plus))).and h27))
    exact Live.close (h3.lam (h5.lam h30))
  decide

theorem Built.sim_Queue_rows : Built (@TreeColors.Queue.rows) (1000000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.prop.localize (fun _ : Unit => digit 0))
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h15 := ((h5.here).down h8).down h10
    let h22 := ((Built.sim_Queue_allowed.localize h10.plus).call ((((h3.here).down h5).down h8).down h10)).call h11
    let h23 := (h8.here).down h10
    let h27 := h10.every ((((Built.less.localize h10.plus).call h11).call h15).imp (h22.call (h23.call h11)))
    let h28 := Area.nat.localize h10.plus
    let h29 := h28.here
    let h30 := Built.less.localize h28.plus
    let h31 := h11.down h28
    let h37 := h23.down h28
    let h42 := ((h30.call h29).call (h15.down h28)).imp (((h37.call h31).is (h37.call h29)).neg)
    exact Live.close (h3.lam (h5.lam (h8.lam (h27.and (h10.every (h28.every (((h30.call h31).call h29).imp h42)))))))
  decide

theorem Built.sim_Queue_reliable : Built (@TreeColors.Queue.reliable) (10000000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.prop.localize (fun _ : Unit => digit 0))
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h10 := (h5.here).down h7
    let h13 := Area.nat.localize h7.plus
    let h14 := h13.arr h13
    let h15 := h14.here
    let h19 := (((h3.here).down h5).down h7).down h14
    let h24 := Area.nat.localize h14.plus
    let h25 := h24.arr h24
    let h26 := h25.here
    let h27 := Area.nat.localize h25.plus
    let h41 := h26.down h27
    let h42 := (((Built.sim_Queue_rows.localize h27.plus).call ((h19.down h25).down h27)).call (h27.here)).call h41
    let h43 := h27.every h42
    let h44 := ((((Live.sim_Agree h27).call ((h10.down h14).down h25)).call (h15.down h25)).call h26).and h43
    let h46 := ((((Built.sim_Queue_rows.localize h14.plus).call h19).call (h8.down h14)).call h15).imp (h25.any h44)
    exact Live.close (h3.lam (h5.lam (h7.lam ((((Built.upto.localize h7.plus).call h10).call h8).and (h14.every h46)))))
  decide

theorem Built.sim_Queue_safe : Built (@TreeColors.Queue.safe) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h9 := (h4.here).down h6
    let h12 := Area.sim_Scan_Box.localize h6.plus
    let h13 := h12.here
    let h15 := h9.down h12
    let h24 := ((Built.sim_Signals_lamp.localize h12.plus).call ((((h2.here).down h4).down h6).down h12)).call h15
    let h29 := (((Built.sim_Queue_reliable.localize h12.plus).call (h24.call h13)).call h15).call (h7.down h12)
    let h31 := h12.every ((((Built.sim_Scan_Size.localize h12.plus).call h15).call h13).imp h29)
    exact Live.close (h2.lam (h4.lam (h6.lam ((((Built.upto.localize h6.plus).call h9).call h7).and h31))))
  decide

theorem Built.sim_Queue_deadline : Built (@TreeColors.Queue.deadline) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Queue_safe.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Queue_table : Built (@TreeColors.Queue.table) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h8 := h7.here
    let h11 := h4.down h7
    let h18 := h7.every ((h11.call (h8.succ)).is ((Built.sim_Queue_deadline.localize h7.plus).call (h11.call h8)))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is (h7.lam h8)).and h18)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Queue.table.eq_1,t0];rfl
      | succ m ih => rw [TreeColors.Queue.table.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Queue.table.eq_1,@TreeColors.Queue.table.eq_2⟩
  decide

theorem Built.sim_Queue_wait : Built (@TreeColors.Queue.wait) (1000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h7 := ((Built.add.localize h1.plus).call h2).call (Live.nat 1 h1.plus)
    exact Live.close (h1.lam (((Built.sim_Queue_table.localize h1.plus).call h7).call h2))
  decide

theorem Built.sim_seventyFirstEntry : Built (@TreeColors.seventyFirstEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventiethEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Loops_windows.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_seventySecondEntry : Built (@TreeColors.seventySecondEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventyFirstEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Queue_wait.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 696 in
theorem victory72 : 2^TreeColors.seventySecondEntry < capacitor :=
  affordable Built.sim_seventySecondEntry (q:=348) (by decide) (by decide)

end
end Kinetic
