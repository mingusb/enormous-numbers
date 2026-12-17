import KineticSlots

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Query_eval : Built (@TreeColors.Query.eval) (1000000000) := by
  apply Built.grow
  · let h3 := Area.bool.localize (fun _ : Unit => digit 0)
    let h5 := ((Area.nat.localize (fun _ : Unit => digit 0)).arr h3).arr h3
    let h6 := (Area.sim_Query_Tree.localize (fun _ : Unit => digit 0)).arr h5
    let h10 := (Area.nat.localize h6.plus).arr (Area.bool.localize h6.plus)
    let h11 := h10.here
    let h12 := Area.bool.localize h10.plus
    let h13 := h12.here
    let h14 := (h6.here).down h10
    let h20 := ((h14.down h12).call ((Built.sim_Query_Tree_leaf.localize h12.plus).call h13)).call (h11.down h12)
    let h24 := Area.nat.localize h10.plus
    let h26 := Area.sim_Query_Tree.localize h24.plus
    let h28 := Area.sim_Query_Tree.localize h26.plus
    let h29 := h28.here
    let h32 := ((h14.down h24).down h26).down h28
    let h35 := ((h24.here).down h26).down h28
    let h37 := (h26.here).down h28
    let h43 := ((h11.down h24).down h26).down h28
    let h44 := (h32.call ((((Built.sim_Query_Tree_ask.localize h28.plus).call h35).call h37).call h29)).call h43
    let h51 := (h32.call h37).call h43
    let h54 := h28.every (h44.is (((h43.call h35).is (Built.b1.localize h28.plus)).ite ((h32.call h29).call h43) h51))
    refine Live.close (Live.solve (h6.lam ((h10.every (h12.every (h20.is h13))).and (h10.every (h24.every (h26.every h54))))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext t x
      induction t with
      | leaf b => exact (u _ _).symm
      | ask i p q h k => rw [TreeColors.Query.eval,v,h,k]
    rintro rfl
    exact ⟨@TreeColors.Query.eval.eq_1,@TreeColors.Query.eval.eq_2⟩
  decide

theorem Built.sim_Query_height : Built (@TreeColors.Query.height) (1000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (Area.sim_Query_Tree.localize (fun _ : Unit => digit 0)).arr h2
    let h4 := h3.here
    let h5 := Area.bool.localize h3.plus
    let h11 := Live.nat 0 h5.plus
    let h13 := h5.every (((h4.down h5).call ((Built.sim_Query_Tree_leaf.localize h5.plus).call (h5.here))).is h11)
    let h14 := Area.nat.localize h3.plus
    let h16 := Area.sim_Query_Tree.localize h14.plus
    let h18 := Area.sim_Query_Tree.localize h16.plus
    let h19 := h18.here
    let h22 := ((h4.down h14).down h16).down h18
    let h27 := (h16.here).down h18
    let h28 := ((Built.sim_Query_Tree_ask.localize h18.plus).call (((h14.here).down h16).down h18)).call h27
    let h36 := ((Built.max.localize h18.plus).call (h22.call h27)).call (h22.call h19)
    let h40 := (h22.call (h28.call h19)).is (((Built.add.localize h18.plus).call h36).call (Live.nat 1 h18.plus))
    refine Live.close (Live.solve (h3.lam (h13.and (h14.every (h16.every (h18.every h40))))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨z0,z1⟩
      funext val
      induction val with
      | leaf b0 => rw [TreeColors.Query.height.eq_1, z0]
      | ask b0 b1 b2 i1 i2 => rw [TreeColors.Query.height.eq_2, z1, i1, i2]
    rintro rfl
    exact ⟨@TreeColors.Query.height.eq_1,@TreeColors.Query.height.eq_2⟩
  decide

theorem Built.sim_Query_Depth : Built (@TreeColors.Query.Depth) (10000000000) := by
  apply Built.grow
  · let h2 := Area.bool.localize (fun _ : Unit => digit 0)
    let h4 := ((Area.nat.localize (fun _ : Unit => digit 0)).arr h2).arr h2
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Query_Tree.localize h6.plus
    let h9 := h8.here
    let h12 := (Area.nat.localize h8.plus).arr (Area.bool.localize h8.plus)
    let h13 := h12.here
    let h21 := ((((h4.here).down h6).down h8).down h12).call h13
    let h27 := ((Built.sim_Query_height.localize h8.plus).call h9).is ((h6.here).down h8)
    let h28 := (h12.every ((((Built.sim_Query_eval.localize h12.plus).call (h9.down h12)).call h13).is h21)).and h27
    exact Live.close (h4.lam (h6.lam (h8.any h28)))
  decide

theorem Built.sim_Query_Optimal : Built (@TreeColors.Query.Optimal) (100000000000) := by
  apply Built.grow
  · let h2 := Area.bool.localize (fun _ : Unit => digit 0)
    let h4 := ((Area.nat.localize (fun _ : Unit => digit 0)).arr h2).arr h2
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h9 := (h4.here).down h6
    let h12 := Area.nat.localize h6.plus
    let h13 := h12.here
    let h21 := ((Built.upto.localize h12.plus).call (h7.down h12)).call h13
    let h23 := h12.every ((((Built.sim_Query_Depth.localize h12.plus).call (h9.down h12)).call h13).imp h21)
    exact Live.close (h4.lam (h6.lam ((((Built.sim_Query_Depth.localize h6.plus).call h9).call h7).and h23)))
  decide

theorem Built.sim_Scan_Size : Built (@TreeColors.Scan.Size) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h4 := h3.here
    let h5 := Built.upto.localize h3.plus
    let h6 := Built.add.localize h3.plus
    let h7 := Built.sim_Machine_cost.localize h3.plus
    let h14 := h7.call ((Built.sim_Scan_Box_e.localize h3.plus).call h4)
    let h17 := (h1.here).down h3
    let h18 := (h5.call ((h6.call (h7.call ((Built.sim_Scan_Box_p.localize h3.plus).call h4))).call h14)).call h17
    let h25 := h7.call ((Built.sim_Scan_Box_d.localize h3.plus).call h4)
    let h28 := (h5.call ((h6.call (h7.call ((Built.sim_Scan_Box_q.localize h3.plus).call h4))).call h25)).call h17
    exact Live.close (h1.lam (h3.lam (h18.and h28)))
  decide

theorem Built.sim_Scan_read : Built (@TreeColors.Scan.read) (100000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Scan_Box.localize (fun _ : Unit => digit 0)
    let h5 := (Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h18 := ((((h1.here).down h5).down h7).down h9).down h11
    let h20 := (Built.sim_Machine_Eval.localize h11.plus).call ((Built.sim_Scan_Box_q.localize h11.plus).call h18)
    let h31 := ((h7.here).down h9).down h11
    let h33 := (Built.toNat.localize h11.plus).call (((((h5.here).down h7).down h9).down h11).call h31)
    let h34 := ((h20.call ((Built.sim_Scan_Box_d.localize h11.plus).call h18)).call ((h9.here).down h11)).call h33
    exact Live.close (h1.lam (h5.lam (h7.lam (h9.lam (h11.lam ((h34.call h31).call (h11.here)))))))
  decide

theorem Built.sim_Scan_Walk : Built (@TreeColors.Scan.Walk) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Scan_Box.localize (fun _ : Unit => digit 0)
    let h5 := (Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.bool.localize h9.plus
    let h13 := Area.nat.localize h11.plus
    let h18 := h13.arr (h13.arr ((Area.bool.localize h11.plus).arr (Area.prop.localize h11.plus)))
    let h19 := h18.here
    let h20 := Area.nat.localize h18.plus
    let h22 := Area.nat.localize h20.plus
    let h23 := h22.here
    let h31 := (((((((h1.here).down h5).down h7).down h9).down h11).down h18).down h20).down h22
    let h38 := ((((((h5.here).down h7).down h9).down h11).down h18).down h20).down h22
    let h40 := (h20.here).down h22
    let h42 := ((((Built.sim_Scan_read.localize h22.plus).call h31).call h38).call h40).call h23
    let h46 := (h19.down h20).down h22
    let h48 := (h46.call h40).call h23
    let h53 := h20.every (h22.every ((h42.call (Live.nat 0 h22.plus)).imp (h48.call (Built.b0.localize h22.plus))))
    let h60 := h20.every (h22.every ((h42.call (Live.nat 1 h22.plus)).imp (h48.call (Built.b1.localize h22.plus))))
    let h61 := Area.nat.localize h22.plus
    let h63 := Area.bool.localize h61.plus
    let h64 := h63.here
    let h71 := ((Built.sim_Scan_read.localize h63.plus).call ((h31.down h61).down h63)).call ((h38.down h61).down h63)
    let h73 := (h40.down h61).down h63
    let h76 := (h23.down h61).down h63
    let h78 := Built.add.localize h63.plus
    let h79 := (h61.here).down h63
    let h85 := (h46.down h61).down h63
    let h94 := ((h85.call h73).call h76).call h64
    let h95 := (((h85.call ((h78.call h73).call (Live.nat 1 h63.plus))).call h79).call h64).imp h94
    let h97 := h63.every ((((h71.call h73).call h76).call ((h78.call h79).call (Live.nat 2 h63.plus))).imp h95)
    let h108 := (h11.here).down h18
    let h109 := ((h19.call ((((h7.here).down h9).down h11).down h18)).call (((h9.here).down h11).down h18)).call h108
    let h115 := h9.lam (h11.lam (h18.every (h53.imp (h60.imp ((h20.every (h22.every (h61.every h97))).imp h109)))))
    refine Live.close (Live.congr (h1.lam (h5.lam (h7.lam h115))) ?_)
    intro _
    funext b0 b1 b2 b3 b4
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Scan.Walk b0 b1) (@TreeColors.Scan.Walk.off b0 b1) (@TreeColors.Scan.Walk.on b0 b1)
        (@TreeColors.Scan.Walk.move b0 b1)
    intro m r h0 h1 h2
    induction m with
    | @off x0 x1 x2 => exact h0 x0 x1 x2
    | @on x0 x1 x2 => exact h1 x0 x1 x2
    | @move x0 x1 x2 x3 x4 _x5 ih0 => exact h2 x0 x1 x2 x3 x4 ih0
  decide

theorem Built.sim_Scan_Computes : Built (@TreeColors.Scan.Computes) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h6 := Area.bool.localize h3.plus
    let h8 := ((Area.nat.localize h3.plus).arr h6).arr h6
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h15 := ((h3.here).down h8).down h10
    let h17 := (Built.sim_Machine_Eval.localize h10.plus).call ((Built.sim_Scan_Box_p.localize h10.plus).call h15)
    let h23 := (((h1.here).down h3).down h8).down h10
    let h25 := Live.nat 0 h10.plus
    let h27 := (((h17.call ((Built.sim_Scan_Box_e.localize h10.plus).call h15)).call h23).call h25).call h25
    let h31 := (Area.nat.localize h10.plus).arr (Area.bool.localize h10.plus)
    let h32 := h31.here
    let h38 := (((Built.sim_Scan_Walk.localize h31.plus).call (h15.down h31)).call h32).call (Live.nat 0 h31.plus)
    let h45 := h31.every ((h38.call (h11.down h31)).call ((((h8.here).down h10).down h31).call h32))
    exact Live.close (h1.lam (h3.lam (h8.lam (h10.any ((h27.call h11).and h45)))))
  decide

theorem Built.sim_Scan_Score : Built (@TreeColors.Scan.Score) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h9 := ((h1.here).down h3).down h5
    let h11 := (h3.here).down h5
    let h14 := Area.bool.localize h5.plus
    let h16 := ((Area.nat.localize h5.plus).arr h14).arr h14
    let h17 := h16.here
    let h23 := (((Built.sim_Scan_Computes.localize h16.plus).call (h9.down h16)).call (h11.down h16)).call h17
    let h29 := h16.any (h23.and (((Built.sim_Query_Optimal.localize h16.plus).call h17).call ((h5.here).down h16)))
    exact Live.close (h1.lam (h3.lam (h5.lam ((((Built.sim_Scan_Size.localize h5.plus).call h9).call h11).and h29))))
  decide

theorem Built.sim_Scan_best : Built (@TreeColors.Scan.best) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.sim_Scan_Box.localize h4.plus
    let h13 := (h4.here).down h6
    let h14 := (((Built.sim_Scan_Score.localize h6.plus).call (((h1.here).down h4).down h6)).call (h6.here)).call h13
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam (h6.any h14))))
  decide

theorem Built.sim_ninthEntry : Built (@TreeColors.ninthEntry) (10000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eighthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Scan_best.localize (fun _ : Unit => digit 0)).call h2)
  decide


theorem queryCheck : 2^TreeColors.ninthEntry < capacitor :=
  affordable Built.sim_ninthEntry (q:=96) (by decide) (by decide)

end
end Kinetic
