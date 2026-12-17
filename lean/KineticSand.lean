import KineticIntervals

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Sand_zero : Built (@TreeColors.Sand.zero) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    exact Live.close (h1.lam (Live.nat 0 h1.plus))
  decide

theorem Built.sim_Sand_add : Built (@TreeColors.Sand.add) (100000000000000) := by
  apply Built.grow
  · let h3 := (Area.int.localize (fun _ : Unit => digit 0)).arr (Area.nat.localize (fun _ : Unit => digit 0))
    let h5 := Area.int.localize h3.plus
    let h7 := Area.int.localize h5.plus
    let h8 := h7.here
    let h14 := (((h3.here).down h5).down h7).call h8
    let h18 := (h8.is ((h5.here).down h7)).ite (((Built.add.localize h7.plus).call h14).call (Live.nat 1 h7.plus)) h14
    exact Live.close (h3.lam (h5.lam (h7.lam h18)))
  decide

theorem Built.sim_Sand_hot : Built (@TreeColors.Sand.hot) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Area.int.localize h1.plus).arr (Area.nat.localize h1.plus)
    let h7 := Area.int.localize h5.plus
    let h8 := h7.here
    let h10 := Built.add.localize h7.plus
    let h12 := Live.nat 2 h7.plus
    let h13 := (Built.mul.localize h7.plus).call h12
    let h14 := (h5.here).down h7
    let h20 := Built.sim_Int_ofNat.localize h7.plus
    let h21 := Live.nat 0 h7.plus
    let h32 := h20.call (Live.nat 1 h7.plus)
    let h34 := h14.call (((Built.int_sub.localize h7.plus).call h8).call h32)
    let h35 := (h10.call ((h8.is (h20.call h21)).ite (h13.call (((h1.here).down h5).down h7)) h21)).call h34
    let h41 := (h10.call h35).call (h14.call (((Built.int_add.localize h7.plus).call h8).call h32))
    let h43 := h7.lam (((Built.upto.localize h7.plus).call ((h10.call (h13.call (h14.call h8))).call h12)).call h41)
    exact Live.close (h1.lam (h5.lam h43))
  decide

theorem Built.sim_Sand_quiet : Built (@TreeColors.Sand.quiet) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Area.int.localize h1.plus).arr (Area.nat.localize h1.plus)
    let h7 := Area.int.localize h5.plus
    let h14 := ((Built.sim_Sand_hot.localize h7.plus).call (((h1.here).down h5).down h7)).call ((h5.here).down h7)
    exact Live.close (h1.lam (h5.lam (h7.every ((h14.call (h7.here)).neg))))
  decide

theorem Built.sim_Sand_Play : Built (@TreeColors.Sand.Play) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h8 := (Area.int.localize h1.plus).arr (h4.arr (h4.arr (Area.prop.localize h1.plus)))
    let h12 := (Area.int.localize h8.plus).arr (Area.nat.localize h8.plus)
    let h14 := Area.nat.localize h12.plus
    let h16 := Area.nat.localize h14.plus
    let h19 := Area.nat.localize h16.plus
    let h24 := ((Area.int.localize h16.plus).arr h19).arr (h19.arr (h19.arr (Area.prop.localize h16.plus)))
    let h25 := h24.here
    let h28 := (Area.int.localize h24.plus).arr (Area.nat.localize h24.plus)
    let h29 := h28.here
    let h30 := Area.nat.localize h28.plus
    let h31 := h30.here
    let h38 := ((((((h1.here).down h8).down h12).down h14).down h16).down h24).down h28
    let h41 := h29.down h30
    let h43 := h25.down h28
    let h47 := (((h43.down h30).call h41).call h31).call h31
    let h49 := h30.every ((((Built.sim_Sand_quiet.localize h30.plus).call (h38.down h30)).call h41).imp h47)
    let h51 := Area.int.localize h28.plus
    let h53 := Area.nat.localize h51.plus
    let h55 := Area.nat.localize h53.plus
    let h57 := Area.nat.localize h55.plus
    let h58 := h57.here
    let h68 := (((h29.down h51).down h53).down h55).down h57
    let h69 := ((Built.sim_Sand_hot.localize h57.plus).call ((((h38.down h51).down h53).down h55).down h57)).call h68
    let h72 := (((h51.here).down h53).down h55).down h57
    let h81 := ((((((((h8.here).down h12).down h14).down h16).down h24).down h28).down h51).down h53).down h55
    let h85 := ((h53.here).down h55).down h57
    let h87 := (h55.here).down h57
    let h92 := (((h43.down h51).down h53).down h55).down h57
    let h101 := ((h92.call h68).call h85).call h58
    let h102 := (((h92.call (((Built.sim_Sand_add.localize h57.plus).call h68).call h72)).call h87).call h58).imp h101
    let h106 := h55.every (h57.every ((h69.call h72).imp (((((h81.down h57).call h72).call h85).call h87).imp h102)))
    let h116 := (h25.call ((((h12.here).down h14).down h16).down h24)).call (((h14.here).down h16).down h24)
    let h120 := (h28.every h49).imp ((h28.every (h51.every (h53.every h106))).imp (h116.call ((h16.here).down h24)))
    refine Live.close (Live.congr (h1.lam (h8.lam (h12.lam (h14.lam (h16.lam (h24.every h120)))))) ?_)
    intro _
    funext b0 b1 b2 b3 b4
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Sand.Play b0 b1) (@TreeColors.Sand.Play.stop b0 b1) (@TreeColors.Sand.Play.spill b0
        b1)
    intro m r h0 h1
    induction m with
    | @stop x0 x1 x2 => exact h0 x0 x1 x2
    | @spill x0 x1 x2 x3 x4 x5 x6 _x7 ih0 => exact h1 x0 x1 x2 x3 x4 x5 x6 ih0
  decide

theorem Built.sim_Sand_runs : Built (@TreeColors.Sand.runs) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := h1.arr (h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0))))
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h12 := ((h5.here).down h7).down h9
    let h15 := (h7.here).down h9
    let h22 := h10.is (((Built.add.localize h9.plus).call h15).call (Live.nat 1 h9.plus))
    let h26 := Area.nat.localize h9.plus
    let h27 := h26.here
    let h28 := h12.down h26
    let h31 := h15.down h26
    let h33 := h10.down h26
    let h37 := Area.int.localize h26.plus
    let h44 := (Built.int_abs.localize h37.plus).call (h37.here)
    let h47 := h37.lam ((h28.down h37).call (((Built.sub.localize h37.plus).call (h27.down h37)).call h44))
    let h49 := Built.sim_Sand_zero.localize h26.plus
    let h52 := (((((Built.sim_Sand_Play.localize h26.plus).call h31).call h47).call h49).call h31).call h33
    let h56 := h7.every (h9.every (h26.every ((((h28.call (h27.succ)).call h31).call h33).is h52)))
    refine Live.close (Live.solve (h5.lam ((h7.every (h9.every ((((h12.call (Live.nat 0 h9.plus)).call h15).call h10).is h22))).and h56)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        funext m b
        cases d with
        | zero => rw [TreeColors.Sand.runs,u]
        | succ d =>
          rw [TreeColors.Sand.runs,v]
          have h (i : Int) : TreeColors.Sand.runs (d-i.natAbs) = f (d-i.natAbs) :=
            ih _ (by omega)
          simp only [h];rfl
    rintro rfl
    exact ⟨@TreeColors.Sand.runs.eq_1,@TreeColors.Sand.runs.eq_2⟩
  decide

theorem Built.sim_Sand_floor : Built (@TreeColors.Sand.floor) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call (((Built.sim_Sand_runs.localize h1.plus).call h2).call h2)))
  decide

theorem Built.sim_Dial_pair : Built (@TreeColors.Dial.pair) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.prod h1)
    let h4 := h3.here
    let h5 := Live.nat 0 h3.plus
    let h7 := Area.nat.localize h3.plus
    let h13 := h7.here
    let h14 := h4.down h7
    let h17 := Area.nat.localize h7.plus
    let h20 := h14.call h13
    let h21 := (Live.snd h17 h17).call h20
    let h27 := ((Built.add.localize h7.plus).call ((Live.fst h17 h17).call h20)).call h21
    let h30 := h7.every ((h14.call (h13.succ)).is (((Live.paired h17 h17).call h21).call h27))
    refine Live.close (Live.solve (h3.lam (((h4.call h5).is (((Live.paired h7 h7).call h5).call (Live.nat 1 h3.plus))).and h30)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Dial.pair.eq_1,t0]
      | succ m ih => rw [TreeColors.Dial.pair.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Dial.pair.eq_1,@TreeColors.Dial.pair.eq_2⟩
  decide

theorem Built.sim_Dial_invisible : Built (@TreeColors.Dial.invisible) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := Area.bool.localize h3.plus
    let h8 := ((Area.nat.localize h3.plus).arr h6).arr h6
    let h9 := h8.here
    let h15 := Area.nat.localize h8.plus
    let h16 := h15.here
    let h17 := h9.down h15
    let h18 := Built.testBit.localize h15.plus
    let h25 := h17.call (h18.call (((Built.add.localize h15.plus).call h16).call (((h3.here).down h8).down h15)))
    let h29 := h15.every (h25.is (h17.call (h18.call h16)))
    let h30 := (((Built.sim_Suite_Allowed.localize h8.plus).call (((h1.here).down h3).down h8)).call h9).imp h29
    exact Live.close (h1.lam (h3.lam (h8.every h30)))
  decide

theorem Built.sim_Dial_reset : Built (@TreeColors.Dial.reset) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.here
    let h11 := (Built.sim_Dial_invisible.localize h3.plus).call ((h1.here).down h3)
    let h12 := Area.nat.localize h3.plus
    let h15 := (Built.sim_Dial_pair.localize h3.plus).call h4
    let h24 := h11.call (((Built.sub.localize h3.plus).call ((Live.snd h12 h12).call h15)).call (Live.nat 1 h3.plus))
    let h25 := (h11.call ((Live.fst h12 h12).call h15)).and h24
    exact Live.close (h1.lam (h3.lam ((((Built.less.localize h3.plus).call (Live.nat 0 h3.plus)).call h4).and h25)))
  decide

theorem Built.sim_Dial_wait : Built (@TreeColors.Dial.wait) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call ((Built.sim_Dial_reset.localize h1.plus).call (h1.here))))
  decide

theorem Built.sim_fortySixthEntry : Built (@TreeColors.fortySixthEntry) (10000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fortyFifthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Sand_floor.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_fortySeventhEntry : Built (@TreeColors.fortySeventhEntry) (100000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fortySixthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Dial_wait.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory47 : 2^TreeColors.fortySeventhEntry < capacitor :=
  affordable Built.sim_fortySeventhEntry (q:=248) (by decide) (by decide)

end
end Kinetic
