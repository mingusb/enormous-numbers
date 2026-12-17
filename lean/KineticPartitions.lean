import KineticGrove

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Dual_Found : Built (@TreeColors.Dual.Found) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.list).arr h7
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.arr h11
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.arr h14
    let h16 := h15.here
    let h17 := Area.nat.localize h15.plus
    let h18 := h17.here
    let h20 := ((h12.here).down h15).down h17
    let h21 := h16.down h17
    let h26 := Area.nat.localize h17.plus
    let h27 := h26.here
    let h28 := Built.less.localize h26.plus
    let h29 := h18.down h26
    let h38 := ((h28.call h29).call ((h21.down h26).call h27)).imp ((h28.call ((h20.down h26).call h29)).call h27)
    let h43 := Built.add.localize h15.plus
    let h48 := (((((h1.here).down h3).down h5).down h9).down h12).down h15
    let h57 := ((((h3.here).down h5).down h9).down h12).down h15
    let h59 := h16.call ((h43.call ((h43.call h48).call (h16.call (Live.nat 1 h15.plus)))).call h57)
    let h65 := h26.arr h26
    let h67 := Area.nat.localize h65.plus
    let h68 := h67.arr h67
    let h69 := h68.here
    let h70 := Area.nat.localize h68.plus
    let h71 := h70.here
    let h73 := ((h65.here).down h68).down h70
    let h74 := h69.down h70
    let h79 := Area.nat.localize h70.plus
    let h80 := h79.here
    let h81 := Built.less.localize h79.plus
    let h82 := h71.down h79
    let h91 := ((h81.call h82).call ((h74.down h79).call h80)).imp ((h81.call ((h73.down h79).call h82)).call h80)
    let h98 := ((h57.down h17).down h65).down h68
    let h99 := h69.call h98
    let h101 := Built.add.localize h68.plus
    let h107 := (h21.down h65).down h68
    let h111 := h101.call ((h101.call (((h48.down h17).down h65).down h68)).call (h107.call (Live.nat 1 h68.plus)))
    let h127 := h70.lam (h73.call ((((h20.down h65).down h68).down h70).call h71))
    let h128 := ((Built.sim_Ramsey_chunk.localize h68.plus).call (h107.call h99)).call h127
    let h131 := (h18.down h65).down h68
    let h132 := (((((((h9.here).down h12).down h15).down h17).down h65).down h68).call h128).is h131
    let h133 := (((Built.upto.localize h68.plus).call h99).call (h111.call h98)).imp h132
    let h135 := h68.every (((h70.every ((h73.call (h74.call h71)).is h71)).and (h70.every (h79.every h91))).imp h133)
    let h137 := h17.any (h65.every h135)
    let h138 := (((Built.less.localize h15.plus).call h59).call ((((h5.here).down h9).down h12).down h15)).and h137
    let h140 := h15.any (((h17.every ((h20.call (h21.call h18)).is h18)).and (h17.every (h26.every h38))).and h138)
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.lam (h9.lam (h12.any h140))))) ?_)
    intro _
    funext n k lim C
    apply propext
    dsimp only
    constructor
    · rintro ⟨x,y,⟨h,t⟩,w,c,f⟩
      exact ⟨⟨x,y,h,t⟩,w,c,fun q => f q.name q.cut ⟨q.hit,q.before⟩⟩
    rintro ⟨p,h,c,f⟩
    exact ⟨p.name,p.cut,⟨p.hit,p.before⟩,h,c,fun u v z => f ⟨u,v,z.1,z.2⟩⟩
  decide

theorem Built.sim_Dual_Counter : Built (@TreeColors.Dual.Counter) (1000000000000000) := by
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
    let h30 := (Built.sim_Dual_Found.localize h11.plus).call (((((h1.here).down h3).down h5).down h7).down h11)
    let h38 := (((h30.call ((((h3.here).down h5).down h7).down h11)).call ((h7.here).down h11)).call h12).neg
    let h39 := (h14.every (((Built.less.localize h14.plus).call ((h12.down h14).call (h14.here))).call h22)).and h38
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam (h11.any h39)))))
  decide

theorem Built.sim_Dual_run : Built (@TreeColors.Dual.run) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h13 := ((Built.sim_Dual_Counter.localize h5.plus).call (((h1.here).down h3).down h5)).call ((h3.here).down h5)
    exact Live.close (h1.lam (h3.lam (h5.lam ((Built.peak.localize h5.plus).call (h13.call (h5.here))))))
  decide

theorem Built.sim_thirtyThirdEntry : Built (@TreeColors.thirtyThirdEntry) (1000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtySecondEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((((Built.sim_Dual_run.localize (fun _ : Unit => digit 0)).call h2).call h2).call h2)
  decide

theorem victory33 : 2^TreeColors.thirtyThirdEntry < capacitor :=
  affordable Built.sim_thirtyThirdEntry (q:=192) (by decide) (by decide)

end
end Kinetic
