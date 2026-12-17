import KineticTraffic

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.coprime : Built (@Nat.Coprime) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h8 := (Built.dvd.localize h5.plus).call h6
    let h16 := (h8.call ((h3.here).down h5)).imp (h6.is (Live.nat 1 h5.plus))
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.every ((h8.call (((h1.here).down h3).down h5)).imp h16)))) ?_)
    intro _
    funext a b
    apply propext
    dsimp only
    rw [Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro h
      exact h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    intro h i p q
    exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd p q)
  decide

theorem Built.sim_Coins_request : Built (@TreeColors.Coins.request) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h14 := (Built.upto.localize h10.plus).call (Live.nat 2 h10.plus)
    let h16 := ((h6.here).down h8).down h10
    let h18 := (h8.here).down h10
    let h28 := (Built.sim_Desk_Spectrum.localize h10.plus).call (((((h2.here).down h4).down h6).down h8).down h10)
    let h32 := h28.call ((((h4.here).down h6).down h8).down h10)
    let h37 := (h32.call h16).and ((h32.call h18).and (h32.call (h10.here)))
    let h39 := (h14.call h18).and ((((Built.coprime.localize h10.plus).call h16).call h18).and h37)
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.lam (h10.lam ((h14.call h16).and h39))))))
  decide

theorem Built.sim_Coins_ways : Built (@TreeColors.Coins.ways) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h18 := (((h5.here).down h7).down h10).down h12
    let h20 := Area.nat.localize h12.plus
    let h21 := h20.here
    let h23 := Built.mul.localize h20.plus
    let h32 := ((h10.here).down h12).down h20
    let h33 := h13.down h20
    let h34 := h32.call h33
    let h35 := (h23.call (((((((h1.here).down h3).down h5).down h7).down h10).down h12).down h20)).call h34
    let h43 := (h23.call ((((((h3.here).down h5).down h7).down h10).down h12).down h20)).call h21
    let h48 := (((Built.add.localize h20.plus).call h35).call h43).is ((((h7.here).down h10).down h12).down h20)
    let h52 := Built.upto.localize h20.plus
    let h54 := h18.down h20
    let h62 := ((h52.call h21).call h54).imp ((h34.is (h32.call h21)).imp (h33.is h21))
    let h65 := h12.every (h20.every (((h52.call h33).call h54).imp h62))
    let h67 := h10.any ((h12.every ((((Built.upto.localize h12.plus).call h13).call h18).imp (h20.any h48))).and h65)
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam h67))))
  decide

theorem Built.sim_Coins_complete : Built (@TreeColors.Coins.complete) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h19 := (((((h2.here).down h4).down h6).down h8).down h10).down h12
    let h24 := ((((h4.here).down h6).down h8).down h10).down h12
    let h27 := ((h8.here).down h10).down h12
    let h29 := (h10.here).down h12
    let h31 := (((((Built.sim_Coins_request.localize h12.plus).call h19).call h24).call h27).call h29).call h13
    let h32 := Area.nat.localize h12.plus
    let h33 := h32.here
    let h40 := ((Built.upto.localize h32.plus).call (((((h6.here).down h8).down h10).down h12).down h32)).call h33
    let h46 := h13.down h32
    let h47 := (((Built.sim_Coins_ways.localize h32.plus).call (h27.down h32)).call (h29.down h32)).call h46
    let h56 := h4.lam (h6.lam (h8.every (h10.every (h12.every (h31.imp (h32.every (h40.imp (h47.call h33))))))))
    exact Live.close (h2.lam h56)
  decide

theorem Built.sim_Coins_threshold : Built (@TreeColors.Coins.threshold) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Coins_complete.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Levels_amplify : Built (@TreeColors.Levels.amplify) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.arr h7
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.arr h10
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.here
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.arr h15
    let h24 := (h11.here).down h13
    let h28 := ((Built.add.localize h13.plus).call (h24.call h14)).call (Live.nat 1 h13.plus)
    let h31 := ((h8.here).down h11).down h13
    let h32 := (((Live.sim_repeatOp (h16.arr h16)).call ((((h4.here).down h8).down h11).down h13)).call h28).call h31
    exact Live.close (h4.lam (h8.lam (h11.lam (h13.lam ((h32.call h24).call h14)))))
  decide

theorem Built.sim_Levels_control81 : Built (@TreeColors.Levels.control81) (100000000000000000) := by
  apply Built.grow
  · exact Live.close (Built.sim_Levels_corridor.localize (fun _ : Unit => digit 0))
  decide

theorem Built.sim_Levels_control82 : Built (@TreeColors.Levels.control82) (1000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control81.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_amplify.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Coins_run : Built (@TreeColors.Coins.run) (100000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Coins_threshold.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Ports_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control82.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_eightySecondEntry : Built (@TreeColors.eightySecondEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightyFirstEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Coins_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 776 in
theorem victory82 : 2^TreeColors.eightySecondEntry < capacitor :=
  affordable Built.sim_eightySecondEntry (q:=388) (by decide) (by decide)

theorem Built.sim_Levels_along : Built (@TreeColors.Levels.along) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := h1.arr (h3.arr h3)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h9 := h8.arr h8
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.arr h11
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.here
    let h20 := (h12.here).down h14
    let h24 := ((Built.add.localize h14.plus).call (h20.call h15)).call (Live.nat 1 h14.plus)
    let h29 := ((((((h5.here).down h9).down h12).down h14).call h24).call (((h9.here).down h12).down h14)).call h20
    exact Live.close (h5.lam (h9.lam (h12.lam (h14.lam (h29.call h15)))))
  decide

theorem Built.sim_Levels_climb : Built (@TreeColors.Levels.climb) (1000000000000000000000) := by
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
    let h13 := Area.nat.localize h10.plus
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.arr h15
    let h17 := h16.arr h16
    let h24 := (h10.here).down h13
    let h25 := (((Live.sim_repeatOp (h17.arr h17)).call (((h5.here).down h10).down h13)).call (h13.here)).call h24
    exact Live.close (h5.lam (h10.lam ((Built.sim_Levels_along.localize h10.plus).call (h13.lam h25))))
  decide

theorem Built.sim_Levels_engine83 : Built (@TreeColors.Levels.engine83) (10000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_amplify.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_climb.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control83 : Built (@TreeColors.Levels.control83) (100000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control82.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine83.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Pasture_edges : Built (@TreeColors.Pasture.edges) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))
    let h6 := Area.nat.localize h4.plus
    let h8 := (h6.prod h6).list
    let h10 := Area.nat.localize h8.plus
    let h12 := (h10.prod h10).list
    let h14 := Area.nat.localize h12.plus
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.here
    let h22 := (h14.here).down h16
    let h23 := (((((h4.here).down h8).down h12).down h14).down h16).call h22
    let h29 := Live.nat 1 h16.plus
    let h33 := (h17.is (Live.nat 0 h16.plus)).or ((h23.call (((Built.sub.localize h16.plus).call h17).call h29)).neg)
    let h34 := Area.nat.localize h16.plus
    let h36 := Live.mem (h34.prod h34)
    let h43 := ((Live.paired h34 h34).call h22).call h17
    let h54 := (h36.call (((h12.here).down h14).down h16)).call h43
    let h55 := ((h23.call (((Built.add.localize h16.plus).call h17).call h29)).neg).imp h54
    let h57 := (h23.call h17).imp ((h33.imp ((h36.call ((((h8.here).down h12).down h14).down h16)).call h43)).and h55)
    exact Live.close (h4.lam (h8.lam (h12.lam (h14.every (h16.every h57)))))
  decide

theorem Built.sim_Pasture_room : Built (@TreeColors.Pasture.room) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := h8.arr (h8.prod h8)
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h17 := ((h6.here).down h10).down h12
    let h22 := Area.nat.localize h12.plus
    let h24 := (h10.here).down h12
    let h25 := h24.call h13
    let h29 := (Live.snd h22 h22).call h25
    let h30 := (((((h4.here).down h6).down h10).down h12).call ((Live.fst h22 h22).call h25)).call h29
    let h33 := h22.here
    let h34 := Built.less.localize h22.plus
    let h35 := h13.down h22
    let h37 := h17.down h22
    let h41 := h24.down h22
    let h47 := ((h34.call h33).call h37).imp (((h41.call h35).is (h41.call h33)).imp (h35.is h33))
    let h50 := h12.every (h22.every (((h34.call h35).call h37).imp h47))
    let h53 := h6.lam (h10.any ((h12.every ((((Built.less.localize h12.plus).call h13).call h17).imp h30)).and h50))
    exact Live.close (h4.lam h53)
  decide

theorem Built.sim_Pasture_fenced : Built (@TreeColors.Pasture.fenced) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h8 := h5.arr (h5.arr (Area.prop.localize h3.plus))
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h14 := (h12.prod h12).list
    let h16 := Area.nat.localize h14.plus
    let h18 := (h16.prod h16).list
    let h20 := Area.nat.localize h18.plus
    let h22 := (h20.prod h20).list
    let h24 := Area.nat.localize h22.plus
    let h26 := (h24.prod h24).list
    let h27 := h26.here
    let h28 := Area.nat.localize h26.plus
    let h30 := Area.nat.localize h28.plus
    let h31 := h30.here
    let h36 := (((((h8.here).down h10).down h14).down h18).down h22).down h26
    let h38 := (h36.down h28).down h30
    let h39 := (h28.here).down h30
    let h42 := Built.upto.localize h30.plus
    let h49 := ((((((h10.here).down h14).down h18).down h22).down h26).down h28).down h30
    let h55 := h30.every (((h38.call h39).call h31).imp (((h42.call h39).call h49).and ((h42.call h31).call h49)))
    let h65 := (((((((h1.here).down h3).down h8).down h10).down h14).down h18).down h22).down h26
    let h67 := Built.sim_Pasture_edges.localize h26.plus
    let h71 := (((h14.here).down h18).down h22).down h26
    let h74 := ((h18.here).down h22).down h26
    let h81 := (h22.here).down h26
    let h85 := Built.add.localize h26.plus
    let h87 := Live.length (h28.prod h28)
    let h96 := h87.call h27
    let h97 := (h85.call ((h85.call ((h85.call (h87.call h71)).call (h87.call h74))).call (h87.call h81))).call h96
    let h104 := ((((((h3.here).down h8).down h10).down h14).down h18).down h22).down h26
    let h105 := ((Built.upto.localize h26.plus).call h97).call h104
    let h106 := (((h67.call (h28.lam (h30.lam ((h38.call h31).call h39)))).call h81).call h27).and h105
    let h107 := (((h67.call h36).call h71).call h74).and h106
    let h109 := (h28.every h55).and ((((Built.sim_Pasture_room.localize h26.plus).call h36).call h65).and h107)
    exact Live.close (h1.lam (h3.lam (h8.any (h10.any (h14.any (h18.any (h22.any (h26.any h109))))))))
  decide

theorem Built.sim_Pasture_enough : Built (@TreeColors.Pasture.enough) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h23 := (h17.call h9).imp (((Built.sim_Pasture_fenced.localize h8.plus).call h9).call ((h6.here).down h8))
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every h23))))
  decide

theorem Built.sim_Pasture_price : Built (@TreeColors.Pasture.price) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Pasture_enough.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Pasture_run : Built (@TreeColors.Pasture.run) (1000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Pasture_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Coins_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control83.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_eightyThirdEntry : Built (@TreeColors.eightyThirdEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightySecondEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Pasture_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 784 in
theorem victory83 : 2^TreeColors.eightyThirdEntry < capacitor :=
  affordable Built.sim_eightyThirdEntry (q:=392) (by decide) (by decide)

end
end Kinetic
