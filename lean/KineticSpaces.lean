import KineticPartitions

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.xorNat : Built ((fun x y : Nat => x ^^^ y)) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h11 := Built.testBit.localize h9.plus
    let h16 := ((h5.here).down h7).down h9
    let h18 := (h7.here).down h9
    let h28 := ((Built.exor.localize h9.plus).call ((h11.call h16).call h10)).call ((h11.call h18).call h10)
    let h30 := h9.every (((h11.call ((((((h3.here).down h5).down h7).down h9).call h16).call h18)).call h10).is h28)
    refine Live.close (Live.solve (h3.lam (h5.every (h7.every h30))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x y
      exact Nat.eq_of_testBit_eq fun i => (Nat.testBit_xor x y i).trans (h _ _ _).symm
    rintro rfl
    exact Nat.testBit_xor
  decide

theorem Built.sim_Binary_applyBits : Built (@TreeColors.Binary.applyBits) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := h2.arr (h1.arr h2)
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h12 := ((h4.here).down h7).down h9
    let h13 := (h7.here).down h9
    let h15 := Live.nat 0 h9.plus
    let h21 := Area.nat.localize h9.plus
    let h22 := h21.here
    let h24 := h13.down h21
    let h25 := (h12.down h21).call h24
    let h28 := h10.down h21
    let h35 := ((Built.power.localize h21.plus).call (Live.nat 2 h21.plus)).call h22
    let h37 := h25.call h22
    let h45 := h37.call (((Built.sub.localize h21.plus).call h28).call h35)
    let h46 := ((Built.xorNat.localize h21.plus).call (h24.call h22)).call h45
    let h47 := (((Built.less.localize h21.plus).call h28).call h35).ite (h37.call h28) h46
    let h51 := h7.every (h9.every (h21.every (((h25.call (h22.succ)).call h28).is h47)))
    refine Live.close (Live.solve (h4.lam ((h7.every (h9.every ((((h12.call h13).call h15).call h10).is h15))).and h51)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m a2
      induction m generalizing a2 with
      | zero => rw [TreeColors.Binary.applyBits.eq_1,t0]
      | succ m ih => rw [TreeColors.Binary.applyBits.eq_2,t1];simp only [ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Binary.applyBits.eq_1,@TreeColors.Binary.applyBits.eq_2⟩
  decide

theorem Built.sim_Binary_Found : Built (@TreeColors.Binary.Found) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.list).arr h7
    let h11 := Area.nat.localize h9.plus
    let h13 := Area.nat.localize h11.plus
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.arr h15
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.arr h18
    let h20 := h19.here
    let h21 := Area.nat.localize h19.plus
    let h22 := h21.here
    let h23 := Built.less.localize h21.plus
    let h24 := h23.call h22
    let h26 := ((h13.here).down h16).down h19
    let h27 := h26.down h21
    let h30 := ((h16.here).down h19).down h21
    let h35 := (Built.power.localize h21.plus).call (Live.nat 2 h21.plus)
    let h38 := (((h11.here).down h13).down h16).down h19
    let h39 := h38.down h21
    let h44 := h24.call h39
    let h45 := h20.down h21
    let h46 := h45.call h22
    let h56 := Area.nat.localize h21.plus
    let h57 := h56.here
    let h58 := Built.less.localize h56.plus
    let h61 := h22.down h56
    let h70 := ((Built.power.localize h56.plus).call (Live.nat 2 h56.plus)).call h61
    let h72 := ((h58.call h57).call ((h45.down h56).call h61)).imp ((h58.call ((h30.down h56).call h57)).call h70)
    let h76 := (h21.every (h44.imp ((h30.call h46).is (h35.call h22)))).and (h21.every (h44.imp (h56.every h72)))
    let h77 := (h21.every (h44.imp ((h23.call h46).call h27))).and h76
    let h85 := (((((h5.here).down h9).down h11).down h13).down h16).down h19
    let h87 := Built.add.localize h19.plus
    let h97 := h20.call (Live.nat 0 h19.plus)
    let h98 := (h87.call ((((((((h1.here).down h3).down h5).down h9).down h11).down h13).down h16).down h19)).call h97
    let h105 := ((((((h3.here).down h5).down h9).down h11).down h13).down h16).down h19
    let h108 := h56.arr h56
    let h110 := Area.nat.localize h108.plus
    let h111 := h110.arr h110
    let h113 := Area.nat.localize h111.plus
    let h114 := h113.here
    let h115 := Built.less.localize h113.plus
    let h116 := h115.call h114
    let h119 := ((h39.down h108).down h111).down h113
    let h122 := ((h108.here).down h111).down h113
    let h127 := (Built.power.localize h113.plus).call (Live.nat 2 h113.plus)
    let h131 := (((h105.down h21).down h108).down h111).down h113
    let h136 := h116.call h131
    let h137 := (h111.here).down h113
    let h138 := h137.call h114
    let h148 := Area.nat.localize h113.plus
    let h149 := h148.here
    let h150 := Built.less.localize h148.plus
    let h153 := h114.down h148
    let h162 := ((Built.power.localize h148.plus).call (Live.nat 2 h148.plus)).call h153
    let h163 := (h150.call ((h122.down h148).call h149)).call h162
    let h167 := h113.every (h136.imp (h148.every (((h150.call h149).call ((h137.down h148).call h153)).imp h163)))
    let h168 := (h113.every (h136.imp ((h122.call h138).is (h127.call h114)))).and h167
    let h169 := (h113.every (h136.imp ((h115.call h138).call h119))).and h168
    let h170 := (h113.every ((h116.call h119).imp ((h115.call (h122.call h114)).call (h127.call h131)))).and h169
    let h188 := (((h30.down h108).down h111).down h113).call h114
    let h190 := h113.lam ((((Built.sim_Binary_applyBits.localize h113.plus).call h122).call h119).call h188)
    let h191 := ((Built.sim_Ramsey_chunk.localize h111.plus).call ((h27.down h108).down h111)).call h190
    let h192 := ((((((((h9.here).down h11).down h13).down h16).down h19).down h21).down h108).down h111).call h191
    let h199 := h21.any (h108.every (h111.every (h170.imp (h192.is ((h22.down h108).down h111)))))
    let h200 := (h38.is ((h87.call h98).call h105)).and h199
    let h201 := (((Built.less.localize h19.plus).call h26).call h85).and h200
    let h202 := ((h21.every ((h24.call h27).imp ((h23.call (h30.call h22)).call (h35.call h39)))).and h77).and h201
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.lam (h9.lam (h11.any (h13.any (h16.any (h19.any h202)))))))) ?_)
    intro _
    funext n k lim C
    apply propext
    dsimp only
    constructor
    · rintro ⟨m,l,x,y,⟨j,s,a,b⟩,w,d,c,f⟩
      exact ⟨m,l,⟨x,y,j,s,a,b⟩,w,d,c,fun q => f q.col q.pos ⟨q.bound,q.fits,q.pivot,q.early⟩⟩
    rintro ⟨m,l,p,h,d,c,f⟩
    exact ⟨m,l,p.col,p.pos,⟨p.bound,p.fits,p.pivot,p.early⟩,h,d,c,
      fun u v z => f ⟨u,v,z.1,z.2.1,z.2.2.1,z.2.2.2⟩⟩
  decide

theorem Built.sim_Binary_Counter : Built (@TreeColors.Binary.Counter) (100000000000000000) := by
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
    let h30 := (Built.sim_Binary_Found.localize h11.plus).call (((((h1.here).down h3).down h5).down h7).down h11)
    let h38 := (((h30.call ((((h3.here).down h5).down h7).down h11)).call ((h7.here).down h11)).call h12).neg
    let h39 := (h14.every (((Built.less.localize h14.plus).call ((h12.down h14).call (h14.here))).call h22)).and h38
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam (h11.any h39)))))
  decide

theorem Built.sim_Binary_run : Built (@TreeColors.Binary.run) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h12 := (h3.here).down h5
    let h13 := ((Built.sim_Binary_Counter.localize h5.plus).call (((h1.here).down h3).down h5)).call h12
    exact Live.close (h1.lam (h3.lam (h5.lam ((Built.peak.localize h5.plus).call (h13.call (h5.here))))))
  decide

theorem Built.sim_thirtyFourthEntry : Built (@TreeColors.thirtyFourthEntry) (10000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtyThirdEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((((Built.sim_Binary_run.localize (fun _ : Unit => digit 0)).call h2).call h2).call h2)
  decide

theorem victory34 : 2^TreeColors.thirtyFourthEntry < capacitor :=
  affordable Built.sim_thirtyFourthEntry (q:=196) (by decide) (by decide)

end
end Kinetic
