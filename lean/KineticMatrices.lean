import KineticArithmeticZ

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_Duet_pairs {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Duet.pairs (A i)) (1000000000*u0 + 1000000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h2 := h1.here
    let h3 := zA.down h1
    let h7 := h3.down h3
    let h15 := h3.lam (((Live.map h7 (h7.prod h7)).call ((Live.paired h7 h7).call (h3.here))).call (h2.down h3))
    exact (h1.lam (((Live.flatMap h3 (h3.prod h3)).call h15).call h2))
  omega

theorem Built.sim_Vanish_dot : Built (@TreeColors.Vanish.dot) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h3 := h1.prod (h1.prod h1)
    let h5 := Area.int.localize h3.plus
    let h7 := h5.prod (h5.prod h5)
    let h8 := h7.here
    let h9 := Built.int_add.localize h7.plus
    let h10 := Built.int_mul.localize h7.plus
    let h11 := Area.int.localize h7.plus
    let h12 := h11.prod h11
    let h13 := Live.fst h11 h12
    let h14 := (h3.here).down h7
    let h20 := Live.fst h11 h11
    let h21 := Live.snd h11 h12
    let h22 := h21.call h14
    let h25 := h21.call h8
    let h27 := (h10.call (h20.call h22)).call (h20.call h25)
    let h30 := Live.snd h11 h11
    let h34 := (h10.call (h30.call h22)).call (h30.call h25)
    let h36 := h7.lam ((h9.call ((h9.call ((h10.call (h13.call h14)).call (h13.call h8))).call h27)).call h34)
    exact Live.close (h3.lam h36)
  decide

theorem Built.sim_Vanish_act : Built (@TreeColors.Vanish.act) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h3 := h1.prod (h1.prod h1)
    let h5 := h3.prod (h3.prod h3)
    let h7 := Area.int.localize h5.plus
    let h9 := h7.prod (h7.prod h7)
    let h10 := h9.here
    let h11 := Area.int.localize h9.plus
    let h12 := h11.prod h11
    let h14 := Built.sim_Vanish_dot.localize h9.plus
    let h15 := h11.prod h12
    let h16 := h15.prod h15
    let h18 := (h5.here).down h9
    let h26 := (Live.snd h15 h16).call h18
    let h34 := (h14.call ((Live.snd h15 h15).call h26)).call h10
    let h35 := ((Live.paired h11 h11).call ((h14.call ((Live.fst h15 h15).call h26)).call h10)).call h34
    let h37 := h9.lam (((Live.paired h11 h12).call ((h14.call ((Live.fst h15 h16).call h18)).call h10)).call h35)
    exact Live.close (h5.lam h37)
  decide

theorem Built.sim_Vanish_applyAll : Built (@TreeColors.Vanish.applyAll) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h3 := h1.prod (h1.prod h1)
    let h6 := (h3.prod (h3.prod h3)).list
    let h8 := Area.int.localize h6.plus
    let h10 := h8.prod (h8.prod h8)
    let h12 := Area.int.localize h10.plus
    let h14 := h12.prod (h12.prod h12)
    let h19 := (Live.foldr (h14.prod (h14.prod h14)) h14).call (Built.sim_Vanish_act.localize h10.plus)
    exact Live.close (h6.lam (h10.lam ((h19.call (h10.here)).call ((h6.here).down h10))))
  decide

theorem Live.sim_Vanish_triples {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Vanish.triples (A i)) (1000000000000*u0 + 1000000000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h2 := h1.here
    let h3 := zA.down h1
    let h8 := h3.down h3
    let h9 := h8.prod h8
    let h17 := (Live.sim_Duet_pairs h8).call (h2.down h3)
    let h19 := h3.lam (((Live.map h9 (h8.prod h9)).call ((Live.paired h8 h9).call (h3.here))).call h17)
    exact (h1.lam (((Live.flatMap h3 (h3.prod (h3.prod h3))).call h19).call h2))
  omega

theorem Built.sim_Vanish_integers : Built (@TreeColors.Vanish.integers) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h7 := Area.int.localize h3.plus
    let h8 := Live.cons h7
    let h10 := (Built.sim_Int_ofNat.localize h3.plus).call (h3.here)
    let h18 := h3.lam ((h8.call h10).call ((h8.call ((Built.int_neg.localize h3.plus).call h10)).call (Live.nil h7)))
    let h24 := ((Built.add.localize h1.plus).call (h1.here)).call (Live.nat 1 h1.plus)
    let h26 := ((Live.flatMap h3 (Area.int.localize h1.plus)).call h18).call ((Built.range.localize h1.plus).call h24)
    exact Live.close (h1.lam h26)
  decide

theorem Built.sim_Vanish_cap : Built (@TreeColors.Vanish.cap) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Built.power.localize h1.plus
    let h5 := (Built.add.localize h1.plus).call (h1.here)
    let h13 := (h3.call (h5.call (Live.nat 6 h1.plus))).call (Live.nat 2 h1.plus)
    exact Live.close (h1.lam ((h3.call (h5.call (Live.nat 7 h1.plus))).call h13))
  decide

theorem Built.sim_Vanish_menu : Built (@TreeColors.Vanish.menu) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h10 := (Built.sim_Vanish_cap.localize h1.plus).call (h1.here)
    let h12 := (Live.sim_Vanish_triples h3).call ((Built.sim_Vanish_integers.localize h1.plus).call h10)
    exact Live.close (h1.lam ((Live.sim_Vanish_triples (h3.prod (h3.prod h3))).call h12))
  decide

theorem Built.sim_Vanish_Budget : Built (@TreeColors.Vanish.Budget) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h5 := h3.prod (h3.prod h3)
    let h8 := (h5.prod (h5.prod h5)).list
    let h9 := h8.here
    let h11 := Area.int.localize h8.plus
    let h13 := h11.prod (h11.prod h11)
    let h15 := h13.prod (h13.prod h13)
    let h20 := Live.nat 2 h8.plus
    let h24 := (h1.here).down h8
    let h28 := (Built.power.localize h8.plus).call (((Built.add.localize h8.plus).call h24).call (Live.nat 6 h8.plus))
    let h30 := ((Built.mul.localize h8.plus).call h20).call (h28.call h20)
    let h32 := h15.here
    let h33 := Area.int.localize h15.plus
    let h35 := h33.prod (h33.prod h33)
    let h38 := Live.mem (h35.prod (h35.prod h35))
    let h46 := (h38.call ((Built.sim_Vanish_menu.localize h15.plus).call (h24.down h15))).call h32
    let h48 := h15.every (((h38.call (h9.down h15)).call h32).imp h46)
    exact Live.close (h1.lam (h8.lam ((((Built.upto.localize h8.plus).call ((Live.length h15).call h9)).call h30).and h48)))
  decide

theorem Built.sim_Vanish_Mortal : Built (@TreeColors.Vanish.Mortal) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h3 := h1.prod (h1.prod h1)
    let h6 := (h3.prod (h3.prod h3)).list
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.int.localize h8.plus
    let h12 := h10.prod (h10.prod h10)
    let h15 := (h12.prod (h12.prod h12)).list
    let h16 := h15.here
    let h17 := Area.int.localize h15.plus
    let h19 := h17.prod (h17.prod h17)
    let h21 := h19.prod (h19.prod h19)
    let h26 := h21.here
    let h27 := Area.int.localize h21.plus
    let h29 := h27.prod (h27.prod h27)
    let h32 := Live.mem (h29.prod (h29.prod h29))
    let h40 := (h32.call ((((h6.here).down h8).down h15).down h21)).call h26
    let h48 := Area.int.localize h19.plus
    let h53 := (Built.sim_Int_ofNat.localize h19.plus).call (Live.nat 0 h19.plus)
    let h58 := ((Live.paired h48 (h48.prod h48)).call h53).call (((Live.paired h48 h48).call h53).call h53)
    let h59 := (((Built.sim_Vanish_applyAll.localize h19.plus).call (h16.down h19)).call (h19.here)).is h58
    let h61 := (h21.every (((h32.call (h16.down h21)).call h26).imp h40)).and (h19.every h59)
    exact Live.close (h6.lam (h8.lam (h15.any ((((Live.length h21).call h16).is ((h8.here).down h15)).and h61))))
  decide

theorem Built.sim_Vanish_First : Built (@TreeColors.Vanish.First) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h5 := h3.prod (h3.prod h3)
    let h8 := (h5.prod (h5.prod h5)).list
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h16 := (h8.here).down h10
    let h21 := Area.nat.localize h10.plus
    let h22 := h21.here
    let h30 := ((Built.upto.localize h21.plus).call (h11.down h21)).call h22
    let h32 := h21.every ((((Built.sim_Vanish_Mortal.localize h21.plus).call (h16.down h21)).call h22).imp h30)
    let h33 := (((Built.sim_Vanish_Mortal.localize h10.plus).call h16).call h11).and h32
    let h34 := (((Built.sim_Vanish_Budget.localize h10.plus).call (((h1.here).down h8).down h10)).call h16).and h33
    exact Live.close (h1.lam (h8.lam (h10.lam h34)))
  decide

theorem Built.sim_Vanish_size : Built (@TreeColors.Vanish.size) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.int.localize h4.plus
    let h8 := h6.prod (h6.prod h6)
    let h11 := (h8.prod (h8.prod h8)).list
    let h17 := ((Built.sim_Vanish_First.localize h11.plus).call (((h1.here).down h4).down h11)).call (h11.here)
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam (h11.any (h17.call ((h4.here).down h11))))))
  decide

theorem Live.sim_Mix_Each {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Mix.Each (A i)) (100000000000000*u0 + 100000000000000) := by
  apply Live.bump
  · let h2 := zA.arr (Area.prop.localize e)
    let h4 := zA.down h2
    let h7 := h4.prod (h4.prod (h4.prod h4))
    let h8 := h7.here
    let h9 := (h2.here).down h7
    let h10 := h4.down h7
    let h11 := h10.prod h10
    let h12 := h10.prod h11
    let h18 := (Live.snd h10 h12).call h8
    let h23 := (Live.snd h10 h11).call h18
    let h29 := (h9.call ((Live.fst h10 h10).call h23)).and (h9.call ((Live.snd h10 h10).call h23))
    let h32 := h7.lam ((h9.call ((Live.fst h10 h12).call h8)).and ((h9.call ((Live.fst h10 h11).call h18)).and h29))
    exact (h2.lam h32)
  omega

theorem Built.sim_Mix_total : Built (@TreeColors.Mix.total) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h4 := h1.prod (h1.prod (h1.prod h1))
    let h5 := h4.here
    let h6 := Built.int_add.localize h4.plus
    let h7 := Area.int.localize h4.plus
    let h8 := h7.prod h7
    let h9 := h7.prod h8
    let h15 := (Live.snd h7 h9).call h5
    let h21 := (Live.snd h7 h8).call h15
    let h22 := (Live.fst h7 h7).call h21
    let h24 := h6.call ((h6.call ((h6.call ((Live.fst h7 h9).call h5)).call ((Live.fst h7 h8).call h15))).call h22)
    exact Live.close (h4.lam (h24.call ((Live.snd h7 h7).call h21)))
  decide

theorem Built.sim_Mix_flat : Built (@TreeColors.Mix.flat) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h4 := h1.prod (h1.prod (h1.prod h1))
    let h5 := h4.here
    let h6 := Area.int.localize h4.plus
    let h7 := h6.prod h6
    let h9 := h6.prod h7
    let h11 := (Live.snd h6 h9).call h5
    let h14 := (Live.fst h6 h9).call h5
    let h18 := (Live.snd h6 h7).call h11
    let h24 := (((Live.fst h6 h6).call h18).is h14).and (((Live.snd h6 h6).call h18).is h14)
    exact Live.close (h4.lam ((((Live.fst h6 h7).call h11).is h14).and h24))
  decide

theorem Built.sim_Mix_step : Built (@TreeColors.Mix.step) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h4 := h1.prod (h1.prod (h1.prod h1))
    let h7 := h4.prod (h4.prod (h4.prod h4))
    let h9 := Area.int.localize h7.plus
    let h12 := h9.prod (h9.prod (h9.prod h9))
    let h13 := h12.here
    let h14 := Area.int.localize h12.plus
    let h15 := h14.prod h14
    let h16 := h14.prod h15
    let h18 := Built.int_add.localize h12.plus
    let h19 := Built.int_mul.localize h12.plus
    let h20 := Live.fst h14 h16
    let h21 := h14.prod h16
    let h22 := h21.prod h21
    let h23 := h21.prod h22
    let h25 := (h7.here).down h12
    let h26 := (Live.fst h21 h23).call h25
    let h29 := h20.call h13
    let h32 := Built.sim_Vanish_dot.localize h12.plus
    let h33 := Live.snd h14 h16
    let h36 := h33.call h13
    let h38 := (h18.call ((h19.call (h20.call h26)).call h29)).call ((h32.call (h33.call h26)).call h36)
    let h43 := (Live.snd h21 h23).call h25
    let h44 := (Live.fst h21 h22).call h43
    let h52 := (h18.call ((h19.call (h20.call h44)).call h29)).call ((h32.call (h33.call h44)).call h36)
    let h57 := (Live.snd h21 h22).call h43
    let h58 := (Live.fst h21 h21).call h57
    let h66 := (h18.call ((h19.call (h20.call h58)).call h29)).call ((h32.call (h33.call h58)).call h36)
    let h69 := (Live.snd h21 h21).call h57
    let h77 := (h18.call ((h19.call (h20.call h69)).call h29)).call ((h32.call (h33.call h69)).call h36)
    let h79 := ((Live.paired h14 h15).call h52).call (((Live.paired h14 h14).call h66).call h77)
    exact Live.close (h7.lam (h12.lam (((Live.paired h14 h16).call h38).call h79)))
  decide

theorem Built.sim_Mix_evolve : Built (@TreeColors.Mix.evolve) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h4 := h1.prod (h1.prod (h1.prod h1))
    let h8 := (h4.prod (h4.prod (h4.prod h4))).list
    let h10 := Area.int.localize h8.plus
    let h13 := h10.prod (h10.prod (h10.prod h10))
    let h15 := Area.int.localize h13.plus
    let h18 := h15.prod (h15.prod (h15.prod h15))
    let h24 := (Live.foldr (h18.prod (h18.prod (h18.prod h18))) h18).call (Built.sim_Mix_step.localize h13.plus)
    exact Live.close (h8.lam (h13.lam ((h24.call (h13.here)).call ((h8.here).down h13))))
  decide

theorem Built.sim_Mix_radius : Built (@TreeColors.Mix.radius) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := (Built.sim_Vanish_cap.localize h1.plus).call (h1.here)
    exact Live.close (h1.lam (((Built.mul.localize h1.plus).call (Live.nat 21 h1.plus)).call h7))
  decide

theorem Built.sim_Mix_near : Built (@TreeColors.Mix.near) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h10 := Built.sim_Int_ofNat.localize h3.plus
    let h14 := (h1.here).down h3
    let h16 := ((Built.int_mul.localize h3.plus).call (h10.call (Live.nat 4 h3.plus))).call (h10.call h14)
    let h18 := (Built.int_abs.localize h3.plus).call (((Built.int_sub.localize h3.plus).call (h3.here)).call h16)
    exact Live.close (h1.lam (h3.lam (((Built.upto.localize h3.plus).call h18).call h14)))
  decide

theorem Built.sim_Mix_Fair : Built (@TreeColors.Mix.Fair) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h6 := h3.prod (h3.prod (h3.prod h3))
    let h9 := h6.prod (h6.prod (h6.prod h6))
    let h10 := h9.here
    let h11 := Area.int.localize h9.plus
    let h14 := h11.prod (h11.prod (h11.prod h11))
    let h15 := Live.sim_Mix_Each h14
    let h18 := (h1.here).down h9
    let h22 := (h15.call ((Live.sim_Mix_Each h11).call ((Built.sim_Mix_near.localize h9.plus).call h18))).call h10
    let h23 := h14.here
    let h24 := Built.sim_Mix_total.localize h14.plus
    let h25 := h24.call h23
    let h26 := Built.int_mul.localize h14.plus
    let h27 := Built.sim_Int_ofNat.localize h14.plus
    let h33 := (h26.call (h27.call (Live.nat 16 h14.plus))).call (h27.call (h18.down h14))
    let h44 := (h26.call h33).call h25
    let h46 := h14.every ((h24.call (((Built.sim_Mix_step.localize h14.plus).call (h10.down h14)).call h23)).is h44)
    exact Live.close (h1.lam (h9.lam (h22.and (((h15.call (h14.lam (h25.is h33))).call h10).and h46))))
  decide

theorem Built.sim_Mix_Budget : Built (@TreeColors.Mix.Budget) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h6 := h3.prod (h3.prod (h3.prod h3))
    let h10 := (h6.prod (h6.prod (h6.prod h6))).list
    let h11 := h10.here
    let h13 := Area.int.localize h10.plus
    let h16 := h13.prod (h13.prod (h13.prod h13))
    let h19 := h16.prod (h16.prod (h16.prod h16))
    let h24 := Live.nat 2 h10.plus
    let h28 := (h1.here).down h10
    let h31 := ((Built.add.localize h10.plus).call h28).call (Live.nat 6 h10.plus)
    let h34 := ((Built.mul.localize h10.plus).call h24).call (((Built.power.localize h10.plus).call h31).call h24)
    let h36 := h19.here
    let h37 := Area.int.localize h19.plus
    let h40 := h37.prod (h37.prod (h37.prod h37))
    let h51 := (Built.sim_Mix_radius.localize h19.plus).call (h28.down h19)
    let h53 := ((Built.sim_Mix_Fair.localize h19.plus).call h51).call h36
    let h55 := h19.every ((((Live.mem (h40.prod (h40.prod (h40.prod h40)))).call (h11.down h19)).call h36).imp h53)
    let h57 := h10.lam ((((Built.upto.localize h10.plus).call ((Live.length h19).call h11)).call h34).and h55)
    exact Live.close (h1.lam h57)
  decide

theorem Built.sim_Mix_Mixed : Built (@TreeColors.Mix.Mixed) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h4 := h1.prod (h1.prod (h1.prod h1))
    let h8 := (h4.prod (h4.prod (h4.prod h4))).list
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.int.localize h10.plus
    let h15 := h12.prod (h12.prod (h12.prod h12))
    let h19 := (h15.prod (h15.prod (h15.prod h15))).list
    let h20 := h19.here
    let h21 := Area.int.localize h19.plus
    let h24 := h21.prod (h21.prod (h21.prod h21))
    let h27 := h24.prod (h24.prod (h24.prod h24))
    let h32 := h27.here
    let h33 := Area.int.localize h27.plus
    let h36 := h33.prod (h33.prod (h33.prod h33))
    let h40 := Live.mem (h36.prod (h36.prod (h36.prod h36)))
    let h48 := (h40.call ((((h8.here).down h10).down h19).down h27)).call h32
    let h56 := ((Built.sim_Mix_evolve.localize h24.plus).call (h20.down h24)).call (h24.here)
    let h58 := h24.every ((Built.sim_Mix_flat.localize h24.plus).call h56)
    let h59 := (h27.every (((h40.call (h20.down h27)).call h32).imp h48)).and h58
    exact Live.close (h8.lam (h10.lam (h19.any ((((Live.length h27).call h20).is ((h10.here).down h19)).and h59))))
  decide

theorem Built.sim_Mix_First : Built (@TreeColors.Mix.First) (1000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h6 := h3.prod (h3.prod (h3.prod h3))
    let h10 := (h6.prod (h6.prod (h6.prod h6))).list
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h18 := (h10.here).down h12
    let h23 := Area.nat.localize h12.plus
    let h24 := h23.here
    let h32 := ((Built.upto.localize h23.plus).call (h13.down h23)).call h24
    let h34 := h23.every ((((Built.sim_Mix_Mixed.localize h23.plus).call (h18.down h23)).call h24).imp h32)
    let h35 := (((Built.sim_Mix_Mixed.localize h12.plus).call h18).call h13).and h34
    let h36 := (((Built.sim_Mix_Budget.localize h12.plus).call (((h1.here).down h10).down h12)).call h18).and h35
    exact Live.close (h1.lam (h10.lam (h12.lam h36)))
  decide

theorem Built.sim_Mix_size : Built (@TreeColors.Mix.size) (10000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.int.localize h4.plus
    let h9 := h6.prod (h6.prod (h6.prod h6))
    let h13 := (h9.prod (h9.prod (h9.prod h9))).list
    let h19 := ((Built.sim_Mix_First.localize h13.plus).call (((h1.here).down h4).down h13)).call (h13.here)
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam (h13.any (h19.call ((h4.here).down h13))))))
  decide

theorem Built.sim_twentyFourthEntry : Built (@TreeColors.twentyFourthEntry) (1000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentyThirdEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Vanish_size.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_twentyFifthEntry : Built (@TreeColors.twentyFifthEntry) (10000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentyFourthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Mix_size.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory25 : 2^TreeColors.twentyFifthEntry < capacitor :=
  affordable Built.sim_twentyFifthEntry (q:=160) (by decide) (by decide)

end
end Kinetic
