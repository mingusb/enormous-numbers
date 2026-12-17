import KineticBoards

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Capital_fair : Built (@TreeColors.Capital.fair) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := ((Area.bool.localize h1.plus).list).arr (Area.nat.localize h1.plus)
    let h7 := h6.here
    let h8 := Area.bool.localize h6.plus
    let h11 := (h1.here).down h6
    let h13 := h8.list
    let h14 := h13.here
    let h16 := h7.down h13
    let h17 := h16.call h14
    let h21 := (Built.mul.localize h13.plus).call (Live.nat 2 h13.plus)
    let h27 := Live.cons (Area.bool.localize h13.plus)
    let h32 := (Built.add.localize h13.plus).call (h16.call ((h27.call (Built.b0.localize h13.plus)).call h14))
    let h39 := (h32.call (h16.call ((h27.call (Built.b1.localize h13.plus)).call h14))).is (h21.call h17)
    let h41 := h13.every ((((Built.upto.localize h13.plus).call h17).call (h21.call (h11.down h13))).and h39)
    exact Live.close (h1.lam (h6.lam (((h7.call (Live.nil h8)).is h11).and h41)))
  decide

theorem Built.sim_Capital_total : Built (@TreeColors.Capital.total) (10000000000) := by
  apply Built.grow
  · let h3 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := ((Area.bool.localize (fun _ : Unit => digit 0)).list).arr h3
    let h6 := h4.arr (h3.arr h4)
    let h11 := ((Area.bool.localize h6.plus).list).arr (Area.nat.localize h6.plus)
    let h12 := h11.here
    let h13 := (h6.here).down h11
    let h19 := Area.nat.localize h11.plus
    let h20 := h19.here
    let h21 := h13.down h19
    let h22 := h12.down h19
    let h27 := (Area.bool.localize h19.plus).list
    let h28 := h27.here
    let h34 := ((h21.down h27).call (h22.down h27)).call (h20.down h27)
    let h36 := Live.cons (Area.bool.localize h27.plus)
    let h41 := (Built.add.localize h27.plus).call (h34.call ((h36.call (Built.b0.localize h27.plus)).call h28))
    let h47 := h27.lam (h41.call (h34.call ((h36.call (Built.b1.localize h27.plus)).call h28)))
    let h50 := h11.every (h19.every (((h21.call h22).call (h20.succ)).is h47))
    refine Live.close (Live.solve (h6.lam ((h11.every (((h13.call h12).call (Live.nat 0 h11.plus)).is h12)).and h50)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Capital.total.eq_1,t0]
      | succ m ih => rw [TreeColors.Capital.total.eq_2,t1];simp only [ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Capital.total.eq_1,@TreeColors.Capital.total.eq_2⟩
  decide

theorem Built.sim_Capital_noisy : Built (@TreeColors.Capital.noisy) (100000000000) := by
  apply Built.grow
  · let h3 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := ((Area.bool.localize (fun _ : Unit => digit 0)).list).arr h3
    let h6 := h4.arr (h3.arr h4)
    let h11 := ((Area.bool.localize h6.plus).list).arr (Area.nat.localize h6.plus)
    let h12 := h11.here
    let h13 := (h6.here).down h11
    let h18 := (Area.bool.localize h11.plus).list
    let h19 := h18.here
    let h24 := Area.nat.localize h11.plus
    let h25 := h24.here
    let h26 := h13.down h24
    let h27 := h12.down h24
    let h32 := (Area.bool.localize h24.plus).list
    let h33 := h32.here
    let h34 := h27.down h32
    let h36 := Live.cons (Area.bool.localize h32.plus)
    let h39 := (h36.call (Built.b0.localize h32.plus)).call h33
    let h41 := h34.call h33
    let h45 := (h36.call (Built.b1.localize h32.plus)).call h33
    let h49 := Built.add.localize h32.plus
    let h52 := h25.down h32
    let h53 := ((h26.down h32).call h34).call h52
    let h57 := (h49.call (h53.call h39)).call (h53.call h45)
    let h63 := (h49.call h52).call (Live.nat 1 h32.plus)
    let h64 := ((Built.power.localize h32.plus).call (Live.nat 2 h32.plus)).call h63
    let h66 := h32.lam ((((h34.call h39).is h41).and ((h34.call h45).is h41)).ite h57 h64)
    let h69 := h11.every (h24.every (((h26.call h27).call (h25.succ)).is h66))
    let h70 := (h11.every (((h13.call h12).call (Live.nat 0 h11.plus)).is (h18.lam (Live.nat 0 h18.plus)))).and h69
    refine Live.close (Live.solve (h6.lam h70) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Capital.noisy.eq_1,t0]
      | succ m ih => rw [TreeColors.Capital.noisy.eq_2,t1];simp only [ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Capital.noisy.eq_1,@TreeColors.Capital.noisy.eq_2⟩
  decide

theorem Built.sim_Capital_good : Built (@TreeColors.Capital.good) (10000000000000) := by
  apply Built.grow
  · let h4 := ((Area.bool.localize (fun _ : Unit => digit 0)).list).arr (Area.nat.localize (fun _ : Unit => digit 0))
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h12 := Live.nat 2 h8.plus
    let h19 := ((Built.sim_Capital_noisy.localize h8.plus).call (((h4.here).down h6).down h8)).call h9
    let h21 := (h6.here).down h8
    let h24 := Live.nil (Area.bool.localize h8.plus)
    let h25 := (((Built.sim_Capital_total.localize h8.plus).call h19).call h21).call h24
    let h33 := ((Built.power.localize h8.plus).call h12).call (((Built.add.localize h8.plus).call h21).call h9)
    let h34 := ((Built.less.localize h8.plus).call (((Built.mul.localize h8.plus).call h12).call h25)).call h33
    exact Live.close (h4.lam (h6.lam (h8.lam h34)))
  decide

theorem Built.sim_Capital_enough : Built (@TreeColors.Capital.enough) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h11 := ((Area.bool.localize h6.plus).list).arr (Area.nat.localize h6.plus)
    let h12 := h11.here
    let h16 := ((h4.here).down h6).down h11
    let h19 := ((Built.add.localize h11.plus).call h16).call (Live.nat 1 h11.plus)
    let h22 := Area.nat.localize h11.plus
    let h23 := h22.here
    let h24 := Built.upto.localize h22.plus
    let h42 := (Built.sub.localize h22.plus).call ((((((h2.here).down h4).down h6).down h11).down h22).call h23)
    let h44 := (((Built.sim_Capital_good.localize h22.plus).call (h12.down h22)).call h23).call (h42.call h23)
    let h45 := ((h24.call h23).call (((h6.here).down h11).down h22)).and h44
    let h47 := h22.any (((h24.call (h16.down h22)).call h23).and h45)
    let h51 := h4.lam (h6.lam (h11.every ((((Built.sim_Capital_fair.localize h11.plus).call h19).call h12).imp h47)))
    exact Live.close (h2.lam h51)
  decide

theorem Built.sim_Capital_delay : Built (@TreeColors.Capital.delay) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h8 := h7.here
    let h13 := h7.lam (((Built.add.localize h7.plus).call h8).call (Live.nat 1 h7.plus))
    let h15 := h4.down h7
    let h18 := Area.nat.localize h7.plus
    let h26 := ((Built.sim_Capital_enough.localize h18.plus).call ((h15.down h18).call (h8.down h18))).call (h18.here)
    let h30 := h7.every ((h15.call (h8.succ)).is (h18.lam ((Built.mini.localize h18.plus).call h26)))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is h13).and h30)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Capital.delay.eq_1,t0]
      | succ m ih => rw [TreeColors.Capital.delay.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Capital.delay.eq_1,@TreeColors.Capital.delay.eq_2⟩
  decide

theorem Built.sim_Powers_points : Built (@TreeColors.Powers.points) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.prod h3
    let h5 := h4.here
    let h6 := Area.nat.localize h4.plus
    let h13 := Built.add.localize h6.plus
    let h14 := Area.nat.localize h6.plus
    let h16 := h5.down h6
    let h25 := (h13.call (h6.here)).call (Live.nat 1 h6.plus)
    let h26 := ((Built.power.localize h6.plus).call ((Live.snd h14 h14).call h16)).call h25
    let h32 := (Built.range.localize h4.plus).call ((h1.here).down h4)
    let h33 := ((Live.map h6 h6).call (h6.lam ((h13.call ((Live.fst h14 h14).call h16)).call h26))).call h32
    exact Live.close (h1.lam (h4.lam (((Live.cons h6).call ((Live.fst h6 h6).call h5)).call h33)))
  decide

theorem Built.sim_Powers_present : Built (@TreeColors.Powers.present) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := h5.arr (h5.arr h5)
    let h9 := Area.nat.localize h7.plus
    let h11 := h9.arr (h9.prod h9)
    let h13 := Area.nat.localize h11.plus
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.here
    let h19 := Built.add.localize h15.plus
    let h24 := (((((h1.here).down h3).down h7).down h11).down h13).down h15
    let h26 := Area.nat.localize h15.plus
    let h29 := ((h11.here).down h13).down h15
    let h35 := Live.nat 2 h15.plus
    let h36 := (h19.call ((h19.call h24).call ((Live.fst h26 h26).call (h29.call (Live.nat 0 h15.plus))))).call h35
    let h44 := h26.here
    let h45 := Area.nat.localize h26.plus
    let h48 := Built.add.localize h26.plus
    let h49 := h24.down h26
    let h50 := h48.call h49
    let h51 := h16.down h26
    let h54 := h29.down h26
    let h56 := ((Built.sim_Powers_points.localize h26.plus).call (h50.call h51)).call (h54.call h51)
    let h59 := Built.less.localize h26.plus
    let h60 := h59.call h44
    let h66 := h60.call ((((((h3.here).down h7).down h11).down h13).down h15).down h26)
    let h68 := h26.every ((((Live.mem h45).call h56).call h44).imp h66)
    let h69 := (((Built.upto.localize h15.plus).call h35).call ((Live.snd h26 h26).call (h29.call h16))).and h68
    let h80 := Live.nat 2 h26.plus
    let h82 := h60.call ((h48.call (h50.call ((Live.fst h45 h45).call (h54.call (Live.nat 0 h26.plus))))).call h80)
    let h83 := h45.here
    let h84 := Area.nat.localize h45.plus
    let h88 := h49.down h45
    let h90 := h51.down h45
    let h92 := (Built.sim_Powers_points.localize h45.plus).call (((Built.add.localize h45.plus).call h88).call h90)
    let h93 := h54.down h45
    let h98 := h84.here
    let h106 := (h44.down h45).down h84
    let h107 := ((Built.add.localize h84.plus).call (h88.down h84)).call h106
    let h111 := ((Built.sim_Powers_points.localize h84.plus).call h107).call ((h93.down h84).call h106)
    let h115 := h83.down h84
    let h125 := ((((((((h7.here).down h11).down h13).down h15).down h26).down h45).down h84).call h115).call h98
    let h130 := h125.is (((((h13.here).down h15).down h26).down h45).down h84)
    let h131 := (((Built.less.localize h84.plus).call h115).call h98).and h130
    let h133 := h84.every ((((Live.mem (Area.nat.localize h84.plus)).call h111).call h98).imp h131)
    let h136 := h82.imp (h45.every ((((Live.mem h84).call (h92.call (h93.call h90))).call h83).imp h133))
    let h139 := h15.every (h26.every (((h59.call h51).call h44).imp h136))
    let h141 := h13.any ((h15.every ((((Built.less.localize h15.plus).call h16).call h36).imp h69)).and h139)
    exact Live.close (h1.lam (h3.lam (h7.lam (h11.any h141))))
  decide

theorem Built.sim_Powers_all : Built (@TreeColors.Powers.all) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := h5.arr (h5.arr h5)
    let h8 := h7.here
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h18 := (((h8.down h9).down h11).call ((h9.here).down h11)).call (h11.here)
    let h21 := ((h1.here).down h3).down h7
    let h26 := h9.every (h11.every (((Built.less.localize h11.plus).call h18).call ((h21.down h9).down h11)))
    let h32 := h26.imp ((((Built.sim_Powers_present.localize h7.plus).call h21).call ((h3.here).down h7)).call h8)
    exact Live.close (h1.lam (h3.lam (h7.every h32)))
  decide

theorem Built.sim_Powers_size : Built (@TreeColors.Powers.size) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call ((Built.sim_Powers_all.localize h1.plus).call (h1.here))))
  decide

theorem Built.sim_fortyNinthEntry : Built (@TreeColors.fortyNinthEntry) (10000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fortyEighthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Capital_delay.localize (fun _ : Unit => digit 0)).call h2).call h2)
  decide

theorem Built.sim_fiftiethEntry : Built (@TreeColors.fiftiethEntry) (100000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fortyNinthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Powers_size.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 520 in
theorem victory50 : 2^TreeColors.fiftiethEntry < capacitor :=
  affordable Built.sim_fiftiethEntry (q:=260) (by decide) (by decide)

end
end Kinetic
