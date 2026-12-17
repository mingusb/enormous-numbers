import KineticMachinesII

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Breakup_balance : Built (@TreeColors.Breakup.balance) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h7 := Area.nat.localize h4.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h17 := ((h4.here).down h7).down h9
    let h18 := ((Built.sim_Desk_Spectrum.localize h9.plus).call ((((h2.here).down h4).down h7).down h9)).call h17
    let h21 := (h7.here).down h9
    let h24 := Built.mod.localize h9.plus
    let h26 := Live.nat 2 h9.plus
    let h30 := ((h24.call h21).call h26).is ((h24.call h10).call h26)
    let h34 := (h9.any ((h18.call h10).and ((((Built.upto.localize h9.plus).call h21).call h10).and h30))).neg
    refine Live.close (Live.congr (h2.lam (h4.lam ((Built.mini.localize h4.plus).call (h7.lam h34)))) ?_)
    intro _
    funext f n
    rw [TreeColors.Breakup.exactBalance]
    apply congrArg TreeColors.minimum
    funext h
    exact propext (not_congr (TreeColors.Breakup.split f n h).symm)
  decide

theorem Built.sim_Breakup_run : Built (@TreeColors.Breakup.run) (100000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h3 := Area.nat.localize h1.plus
    let h9 := Built.sim_Clocks_run.localize h1.plus
    let h10 := (((Live.sim_repeatOp (h3.arr h3)).call (Built.sim_Breakup_balance.localize h1.plus)).call h2).call h9
    exact Live.close (h1.lam (h10.call h2))
  decide

theorem Built.sim_eightiethEntry : Built (@TreeColors.eightiethEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventyNinthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Breakup_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 760 in
theorem victory80 : 2^TreeColors.eightiethEntry < capacitor :=
  affordable Built.sim_eightiethEntry (q:=380) (by decide) (by decide)

theorem Built.sim_Desk_pool : Built (@TreeColors.Desk.pool) (100000000000000) := by
  apply Built.grow
  · let h3 := (Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).list
    let h4 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h3
    let h5 := h4.here
    let h11 := Area.nat.localize h4.plus
    let h12 := h11.here
    let h13 := h5.down h11
    let h16 := Area.sim_Desk_Cmd.localize h11.plus
    let h17 := Live.append h16
    let h18 := Live.cons h16
    let h36 := (h18.call (Built.sim_Desk_Cmd_sub.localize h11.plus)).call (Live.nil h16)
    let h37 := (h18.call (Built.sim_Desk_Cmd_swap.localize h11.plus)).call h36
    let h38 := (h18.call (Built.sim_Desk_Cmd_del.localize h11.plus)).call h37
    let h39 := (h18.call (Built.sim_Desk_Cmd_dup.localize h11.plus)).call h38
    let h40 := (h18.call (Built.sim_Desk_Cmd_dec.localize h11.plus)).call h39
    let h41 := (h18.call (Built.sim_Desk_Cmd_inc.localize h11.plus)).call h40
    let h42 := (h18.call (Built.sim_Desk_Cmd_ask.localize h11.plus)).call h41
    let h45 := Live.map h16 h16
    let h48 := h13.call h12
    let h53 := (h45.call (Built.sim_Desk_Cmd_loop.localize h11.plus)).call h48
    let h54 := (h17.call ((h45.call (Built.sim_Desk_Cmd_call.localize h11.plus)).call h48)).call h53
    let h56 := h17.call ((h17.call ((h18.call (Built.sim_Desk_Cmd_reset.localize h11.plus)).call h42)).call h54)
    let h59 := Area.sim_Desk_Cmd.localize h16.plus
    let h66 := (h13.down h16).call (h12.down h16)
    let h67 := ((Live.map h59 h59).call ((Built.sim_Desk_Cmd_seq.localize h16.plus).call (h16.here))).call h66
    let h73 := h11.every ((h13.call (h12.succ)).is (h56.call (((Live.flatMap h16 h16).call (h16.lam h67)).call h48)))
    refine Live.close (Live.solve (h4.lam (((h5.call (Live.nat 0 h4.plus)).is (Live.nil (Area.sim_Desk_Cmd.localize h4.plus))).and h73)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Desk.pool.eq_1,t0]
      | succ m ih => rw [TreeColors.Desk.pool.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Desk.pool.eq_1,@TreeColors.Desk.pool.eq_2⟩
  decide

theorem Live.sim_Ports_once {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Ports.once (A i)) (10000000*u0 + 10000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h2 := h1.arr h1
    let h3 := h2.here
    let h4 := zA.down h2
    let h5 := Live.nil h4
    let h9 := h4.down h4
    let h10 := h9.list
    let h11 := h10.here
    let h13 := (h3.down h4).down h10
    let h14 := h9.down h10
    let h16 := (h4.here).down h10
    let h17 := (Live.cons h14).call h16
    let h23 := h13.call h11
    let h27 := h10.every ((h13.call (h17.call h11)).is ((((Live.mem h14).call h11).call h16).ite h23 (h17.call h23)))
    refine Live.solve (h2.lam (((h3.call h5).is h5).and (h4.every h27))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      induction l with
      | nil => exact b.symm
      | cons x l ih =>
        rw [TreeColors.Ports.once,t,ih]
        by_cases w : x ∈ l <;> simp [containsItem,w]
    rintro rfl
    refine ⟨rfl,fun x l => ?_⟩
    rw [TreeColors.Ports.once]
    by_cases w : x ∈ l <;> simp [containsItem,w]
  omega

theorem Live.sim_Ports_valid {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) {B : ι → Type} [∀ i, Code (B i)] {u1 : Nat} (zB : Zone e B u1) :
    Live e (fun i => @TreeColors.Ports.valid (A i) (B i)) (10000000*u0 + 10000000*u1 + 10000000) := by
  apply Live.bump
  · let h1 := zA.arr zB
    let h3 := zA.down h1
    let h5 := h3.arr (zB.down h1)
    let h7 := h3.down h5
    let h8 := h7.list
    let h10 := Area.nat.localize h8.plus
    let h13 := (h7.down h8).down h10
    let h15 := h13.arr (Area.nat.localize h10.plus)
    let h17 := h13.down h15
    let h18 := h17.here
    let h19 := h17.down h17
    let h23 := (((h8.here).down h10).down h15).down h17
    let h25 := ((Live.mem h19).call h23).call h18
    let h27 := (h15.here).down h17
    let h33 := h25.imp (((Built.less.localize h17.plus).call (h27.call h18)).call (((h10.here).down h15).down h17))
    let h35 := h19.here
    let h41 := h27.down h19
    let h42 := h18.down h19
    let h51 := ((((((h1.here).down h5).down h8).down h10).down h15).down h17).down h19
    let h59 := (((((h5.here).down h8).down h10).down h15).down h17).down h19
    let h65 := (((h51.call h42).is (h51.call h35)).or ((h59.call h42).is (h59.call h35))).imp (h42.is h35)
    let h66 := ((h41.call h42).is (h41.call h35)).imp h65
    let h70 := h17.every (h25.imp (h19.every ((((Live.mem (h19.down h19)).call (h23.down h19)).call h35).imp h66)))
    exact (h1.lam (h5.lam (h8.lam (h10.lam (h15.lam ((h17.every h33).and h70))))))
  omega

theorem Built.sim_Ports_leftPort : Built (@TreeColors.Ports.leftPort) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h4 := h1.prod (h1.prod (Area.nat.localize (fun _ : Unit => digit 0)))
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    exact Live.close (h4.lam ((Live.fst h6 (h6.prod (Area.nat.localize h4.plus))).call (h4.here)))
  decide

theorem Built.sim_Ports_rightPort : Built (@TreeColors.Ports.rightPort) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h4 := h1.prod (h1.prod (Area.nat.localize (fun _ : Unit => digit 0)))
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h7 := Area.nat.localize h4.plus
    exact Live.close (h4.lam ((Live.fst h6 h7).call ((Live.snd h6 (h6.prod h7)).call (h4.here))))
  decide

theorem Built.sim_Ports_load : Built (@TreeColors.Ports.load) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h8 := Area.sim_Desk_Cmd.localize h6.plus
    let h19 := ((Built.sim_Desk_Cmd_seq.localize h8.plus).call ((h6.here).down h8)).call (h8.here)
    let h20 := ((Built.sim_Desk_Solves.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h19
    let h27 := h4.lam (h6.lam (h8.lam ((Built.mini.localize h8.plus).call (h20.call (((h4.here).down h6).down h8)))))
    exact Live.close (h2.lam h27)
  decide

theorem Built.sim_Ports_traffic : Built (@TreeColors.Ports.traffic) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h9 := h6.prod (h6.prod (Area.nat.localize h4.plus))
    let h13 := Area.sim_Desk_Cmd.localize h6.plus
    let h18 := h13.here
    let h19 := Area.nat.localize h13.plus
    let h20 := Area.sim_Desk_Cmd.localize h13.plus
    let h25 := Area.sim_Desk_Cmd.localize h19.plus
    let h26 := Area.nat.localize h19.plus
    let h29 := (h6.here).down h13
    let h35 := ((Live.paired h25 h26).call (h18.down h19)).call (h19.here)
    let h37 := h19.lam (((Live.paired h25 (h25.prod h26)).call (h29.down h19)).call h35)
    let h45 := h5.down h6
    let h46 := h45.down h13
    let h47 := ((Built.sim_Ports_load.localize h13.plus).call ((((h2.here).down h4).down h6).down h13)).call h46
    let h50 := (Built.range.localize h13.plus).call ((h47.call h29).call h18)
    let h52 := h13.lam (((Live.map h19 (h20.prod (h20.prod h19))).call h37).call h50)
    let h55 := (Built.sim_Desk_pool.localize h6.plus).call h45
    let h57 := h6.lam (((Live.flatMap h13 (h13.prod (h13.prod (Area.nat.localize h6.plus)))).call h52).call h55)
    let h61 := ((Live.flatMap h6 h9).call h57).call ((Built.sim_Desk_pool.localize h4.plus).call h5)
    exact Live.close (h2.lam (h4.lam ((Live.sim_Ports_once h9).call h61)))
  decide

theorem Built.sim_Ports_cost : Built (@TreeColors.Ports.cost) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h5 := (h1.prod (h1.prod (Area.nat.localize (fun _ : Unit => digit 0)))).list
    let h8 := Area.nat.localize h5.plus
    let h10 := Area.sim_Desk_Cmd.localize h8.plus
    let h11 := Area.nat.localize h8.plus
    let h14 := (h10.prod (h10.prod h11)).arr h11
    let h16 := Area.sim_Desk_Cmd.localize h14.plus
    let h21 := Built.sim_Ports_leftPort.localize h14.plus
    let h23 := Built.sim_Ports_rightPort.localize h14.plus
    let h24 := ((Live.sim_Ports_valid (h16.prod (h16.prod (Area.nat.localize h14.plus))) h16).call h21).call h23
    let h31 := h14.any (((h24.call (((h5.here).down h8).down h14)).call ((h8.here).down h14)).call (h14.here))
    exact Live.close (h5.lam ((Built.mini.localize h5.plus).call (h8.lam h31)))
  decide

theorem Built.sim_Ports_switchTime : Built (@TreeColors.Ports.switchTime) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Ports_traffic.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.sim_Ports_cost.localize h4.plus).call h10)))
  decide

theorem Built.sim_Levels_corridor : Built (@TreeColors.Levels.corridor) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h10 := Area.nat.localize h8.plus
    let h17 := (h6.here).down h8
    let h21 := ((Built.add.localize h8.plus).call (h17.call h9)).call (Live.nat 1 h8.plus)
    let h24 := ((((Live.sim_repeatOp (h10.arr h10)).call (((h3.here).down h6).down h8)).call h21).call h17).call h9
    exact Live.close (h3.lam (h6.lam (h8.lam h24)))
  decide

theorem Built.sim_Ports_run : Built (@TreeColors.Ports.run) (10000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Ports_switchTime.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Breakup_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_corridor.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_eightyFirstEntry : Built (@TreeColors.eightyFirstEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightiethEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Ports_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 768 in
theorem victory81 : 2^TreeColors.eightyFirstEntry < capacitor :=
  affordable Built.sim_eightyFirstEntry (q:=384) (by decide) (by decide)

end
end Kinetic
