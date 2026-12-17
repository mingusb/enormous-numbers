import KineticMosaic

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Stone_put : Built (@TreeColors.Stone.put) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    exact Live.close (h1.lam (h3.lam (h5.lam ((h6.is (((h1.here).down h3).down h5)).ite ((h3.here).down h5) h6))))
  decide

theorem Built.sim_Stone_starts : Built (@TreeColors.Stone.starts) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h5 := h4.here
    let h8 := (h1.here).down h4
    let h11 := ((Built.add.localize h4.plus).call h8).call (Live.nat 1 h4.plus)
    let h15 := (Area.nat.localize h4.plus).list
    let h23 := (h5.down h15).is (((Live.cons (Area.nat.localize h15.plus)).call (h8.down h15)).call (h15.here))
    exact Live.close (h1.lam (h4.lam ((((Built.sim_Alphabet_Good.localize h4.plus).call h11).call h5).and (h15.any h23))))
  decide

theorem Built.sim_Grove_plug : Built (@TreeColors.Grove.plug) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h14 := ((Built.sim_Stone_put.localize h6.plus).call (((h1.here).down h4).down h6)).call (h6.here)
    exact Live.close (h1.lam (h4.lam (h6.lam (((Live.map h8 h8).call h14).call ((h4.here).down h6)))))
  decide

theorem Built.sim_Grove_level : Built (@TreeColors.Grove.level) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.list
    let h3 := h1.arr h2
    let h8 := h1.arr (h2.arr (h3.arr ((h1.arr h1).arr h3)))
    let h10 := Area.nat.localize h8.plus
    let h13 := (Area.nat.localize h10.plus).list
    let h15 := Area.nat.localize h13.plus
    let h17 := h15.arr (h15.list)
    let h19 := Area.nat.localize h17.plus
    let h20 := h19.arr h19
    let h21 := h20.here
    let h25 := ((((h8.here).down h10).down h13).down h17).down h20
    let h28 := (((h10.here).down h13).down h17).down h20
    let h31 := ((h13.here).down h17).down h20
    let h33 := (h17.here).down h20
    let h39 := h20.every ((((((h25.call h28).call h31).call h33).call h21).call (Live.nat 0 h20.plus)).is h31)
    let h43 := Area.nat.localize h20.plus
    let h44 := h43.here
    let h46 := h28.down h43
    let h50 := h33.down h43
    let h52 := h21.down h43
    let h53 := ((((h25.down h43).call h46).call (h31.down h43)).call h50).call h52
    let h65 := (((Built.sim_Grove_plug.localize h43.plus).call h46).call (h50.call h44)).call (h52.call h44)
    let h67 := (h53.call (h44.succ)).is (((Live.append (Area.nat.localize h43.plus)).call (h53.call h44)).call h65)
    let h72 := h10.every (h13.every (h17.every (h20.every (h43.every h67))))
    refine Live.close (Live.solve (h8.lam ((h10.every (h13.every (h17.every h39))).and h72)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 a2 a3 m
      induction m with
      | zero => rw [TreeColors.Grove.level.eq_1,t0]
      | succ m ih => rw [TreeColors.Grove.level.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Grove.level.eq_1,@TreeColors.Grove.level.eq_2⟩
  decide

theorem Built.sim_Grove_Tree : Built (@TreeColors.Grove.Tree) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h6 := Area.nat.localize h4.plus
    let h8 := h6.arr (h6.list)
    let h12 := ((h1.here).down h4).down h8
    let h16 := Area.nat.localize h8.plus
    let h22 := ((h8.here).down h16).call (h16.here)
    let h24 := h16.every (((Built.sim_Stone_starts.localize h16.plus).call (h12.down h16)).call h22)
    let h26 := h8.lam ((((Built.sim_Alphabet_Good.localize h8.plus).call h12).call ((h4.here).down h8)).and h24)
    exact Live.close (h1.lam (h4.lam h26))
  decide

theorem Built.sim_Grove_depth : Built (@TreeColors.Grove.depth) (10000000000000000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h4 := Area.nat.localize h2.plus
    let h6 := h4.arr (h4.list)
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h17 := ((Built.sim_Grove_level.localize h8.plus).call (Live.nat 0 h8.plus)).call (((h2.here).down h6).down h8)
    let h20 := h10.here
    let h24 := ((h17.call ((h6.here).down h8)).call (h10.lam (Live.nat 0 h10.plus))).call (h8.here)
    exact Live.close (h2.lam (h6.lam (h8.lam ((Live.length h10).call h24))))
  decide

theorem Built.sim_Grove_Found : Built (@TreeColors.Grove.Found) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := (h5.list).arr h5
    let h10 := (Area.nat.localize h7.plus).list
    let h12 := Area.nat.localize h10.plus
    let h14 := h12.arr (h12.list)
    let h15 := h14.here
    let h20 := ((((h1.here).down h3).down h7).down h10).down h14
    let h22 := (h10.here).down h14
    let h27 := Area.nat.localize h14.plus
    let h34 := ((Built.sim_Grove_depth.localize h14.plus).call h22).call h15
    let h38 := h34.call (((Built.sim_Front_length.localize h14.plus).call h20).call h34)
    let h45 := Area.nat.localize h27.plus
    let h46 := h45.here
    let h51 := (h20.down h27).down h45
    let h55 := (h22.down h27).down h45
    let h58 := (h15.down h27).down h45
    let h59 := ((Built.sim_Grove_depth.localize h45.plus).call h55).call h58
    let h60 := ((Built.sim_Front_length.localize h45.plus).call h51).call h59
    let h62 := Area.nat.localize h45.plus
    let h63 := h62.arr h62
    let h64 := h63.here
    let h65 := Area.nat.localize h63.plus
    let h66 := h65.here
    let h67 := Built.less.localize h65.plus
    let h69 := h46.down h63
    let h75 := h51.down h63
    let h78 := ((h67.call h66).call (h69.down h65)).imp ((h67.call ((h64.down h65).call h66)).call (h75.down h65))
    let h90 := (((Built.sim_Grove_level.localize h63.plus).call h75).call (h55.down h63)).call (h58.down h63)
    let h93 := ((((((h7.here).down h10).down h14).down h27).down h45).down h63).call ((h90.call h64).call h69)
    let h98 := h63.every ((h65.every h78).imp (h93.is (((h27.here).down h45).down h63)))
    let h101 := h27.any (h45.every ((((Built.upto.localize h45.plus).call h46).call h60).imp h98))
    let h102 := (((Built.less.localize h14.plus).call h38).call ((((h3.here).down h7).down h10).down h14)).and h101
    let h103 := (((Built.upto.localize h14.plus).call h20).call ((Live.length h27).call h22)).and h102
    let h106 := h10.any (h14.any (((((Built.sim_Grove_Tree.localize h14.plus).call h20).call h22).call h15).and h103))
    exact Live.close (h1.lam (h3.lam (h7.lam h106)))
  decide

theorem Built.sim_Grove_Counter : Built (@TreeColors.Grove.Counter) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := (h5.list).arr h5
    let h8 := h7.here
    let h10 := (Area.nat.localize h7.plus).list
    let h17 := ((h1.here).down h3).down h7
    let h20 := h10.every (((Built.less.localize h10.plus).call ((h8.down h10).call (h10.here))).call (h17.down h10))
    let h27 := h20.and (((((Built.sim_Grove_Found.localize h7.plus).call h17).call ((h3.here).down h7)).call h8).neg)
    exact Live.close (h1.lam (h3.lam (h7.any h27)))
  decide

theorem Built.sim_Grove_run : Built (@TreeColors.Grove.run) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := h1.lam ((Built.peak.localize h1.plus).call ((Built.sim_Grove_Counter.localize h1.plus).call (h1.here)))
    exact Live.close h7
  decide

theorem Built.sim_thirtySecondEntry : Built (@TreeColors.thirtySecondEntry) (100000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtyFirstEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Grove_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory32 : 2^TreeColors.thirtySecondEntry < capacitor :=
  affordable Built.sim_thirtySecondEntry (q:=188) (by decide) (by decide)

end
end Kinetic
