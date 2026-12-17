import KineticMatrices

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Orders_Perm

def encode : TreeColors.Orders.Perm → Signal
  | .point => pair (digit 0) (digit 0)
  | .fork x0 x1 x2 => pair (digit 1) (pair (send x0) (pair (encode x1) (pair (encode x2) (digit 0))))

theorem unstamp {lft rgt : TreeColors.Orders.Perm} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | point =>
    cases rgt with
    | point =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | fork x0 x1 x2 ih1 ih2 =>
    cases rgt with
    | fork x0b x1b x2b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := ih1 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := ih2 (pairEq.mp q).1
      rw [h0, h1, h2]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Orders.Perm := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (∀ x0 x1 x2, has (field Bool) x0 → has w x1 → has w x2 → has w (pair (digit 1) (pair x0 (pair x1 (pair x2 (digit 0))))))

theorem correct : stable (field TreeColors.Orders.Perm) := by
  refine ⟨?_,?_⟩
  · exact sent TreeColors.Orders.Perm.point
  · intro x0 x1 x2 h0 h1 h2
    obtain ⟨x0b,rfl⟩ := getField (α:=Bool) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Orders.Perm) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Orders.Perm) h2
    exact sent (TreeColors.Orders.Perm.fork x0b x1b x2b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Orders.Perm, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | point => exact p0
  | fork x0 x1 x2 ih1 ih2 => exact p1 _ _ _ (sent x0) ih1 ih2

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h10 := ((h1.relay).relay).relay
    let h11 := ((Trace.input (fun s : Signal => s)).relay).relay
    let h12 := (Trace.input (extend (fun s : Signal => s))).relay
    let h13 := Trace.input (extend (extend (fun s : Signal => s)))
    let h17 := h11.pair (h12.pair (h13.pair (Trace.zero (extend (extend (extend (fun s : Signal => s)))))))
    let h20 := h10.inside h13
    let h21 := h20.ifThen (h10.inside ((Trace.digit 1 (extend (extend (extend (fun s : Signal => s))))).pair h17))
    let h24 := (Area.bool.trace (extend (extend (extend (fun s : Signal => s))))).inside h11
    let h28 := (((h24.ifThen ((h10.inside h12).ifThen h21)).forallWire).forallWire).forallWire
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair (Trace.zero (fun s : Signal => s)))).both h28)
  decide

end Paint_Orders_Perm

theorem Area.sim_Orders_Perm : Area TreeColors.Orders.Perm 20000 :=
  Area.closure Paint_Orders_Perm.correct Paint_Orders_Perm.covered Paint_Orders_Perm.check

theorem Built.sim_Orders_Perm_point : Built TreeColors.Orders.Perm.point 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Orders_Perm_fork : Built TreeColors.Orders.Perm.fork 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.bool
    apply Routed.abs Area.sim_Orders_Perm
    apply Routed.abs Area.sim_Orders_Perm
    exact (Trace.digit 1 _).pair ((((Routed.var _ Bool).wk TreeColors.Orders.Perm).wk TreeColors.Orders.Perm).trace.pair (((Routed.var _ TreeColors.Orders.Perm).wk TreeColors.Orders.Perm).trace.pair ((Routed.var _ TreeColors.Orders.Perm).trace.pair (Trace.zero _))))
  decide

theorem Built.sim_Orders_width : Built (@TreeColors.Orders.width) (1000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (Area.sim_Orders_Perm.localize (fun _ : Unit => digit 0)).arr h2
    let h4 := h3.here
    let h9 := Area.bool.localize h3.plus
    let h11 := Area.sim_Orders_Perm.localize h9.plus
    let h13 := Area.sim_Orders_Perm.localize h11.plus
    let h14 := h13.here
    let h17 := ((h4.down h9).down h11).down h13
    let h22 := (h11.here).down h13
    let h23 := ((Built.sim_Orders_Perm_fork.localize h13.plus).call (((h9.here).down h11).down h13)).call h22
    let h31 := (h17.call (h23.call h14)).is (((Built.add.localize h13.plus).call (h17.call h22)).call (h17.call h14))
    let h34 := h9.every (h11.every (h13.every h31))
    refine Live.close (Live.solve (h3.lam (((h4.call (Built.sim_Orders_Perm_point.localize h3.plus)).is (Live.nat 1 h3.plus)).and h34)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨z0,z1⟩
      funext val
      induction val with
      | point => rw [TreeColors.Orders.width.eq_1, z0]
      | fork b0 b1 b2 i1 i2 => rw [TreeColors.Orders.width,z1,i1,i2];rfl
    rintro rfl
    exact ⟨@TreeColors.Orders.width.eq_1,@TreeColors.Orders.width.eq_2⟩
  decide

theorem Built.sim_Orders_inv : Built (@TreeColors.Orders.inv) (100000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := h2.arr (h2.arr (Area.bool.localize (fun _ : Unit => digit 0)))
    let h6 := (Area.sim_Orders_Perm.localize (fun _ : Unit => digit 0)).arr h5
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h13 := ((h6.here).down h8).down h10
    let h16 := (h8.here).down h10
    let h19 := Built.b0.localize h10.plus
    let h21 := h10.every ((((h13.call (Built.sim_Orders_Perm_point.localize h10.plus)).call h16).call h11).is h19)
    let h23 := Area.bool.localize h10.plus
    let h25 := Area.sim_Orders_Perm.localize h23.plus
    let h27 := Area.sim_Orders_Perm.localize h25.plus
    let h28 := h27.here
    let h31 := ((h13.down h23).down h25).down h27
    let h34 := ((h23.here).down h25).down h27
    let h36 := (h25.here).down h27
    let h42 := ((h16.down h23).down h25).down h27
    let h43 := (h31.call ((((Built.sim_Orders_Perm_fork.localize h27.plus).call h34).call h36).call h28)).call h42
    let h46 := ((h11.down h23).down h25).down h27
    let h48 := Built.less.localize h27.plus
    let h51 := (Built.sim_Orders_width.localize h27.plus).call h36
    let h59 := Built.sub.localize h27.plus
    let h65 := ((h31.call h28).call ((h59.call h42).call h51)).call ((h59.call h46).call h51)
    let h66 := ((h48.call h42).call h51).ite h34 h65
    let h69 := h27.every ((h43.call h46).is (((h48.call h46).call h51).ite (((h31.call h36).call h42).call h46) h66))
    refine Live.close (Live.solve (h6.lam ((h8.every h21).and (h8.every (h10.every (h23.every (h25.every h69)))))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext p i j
      induction p generalizing i j with
      | point => exact (u i j).symm
      | fork s p q x y => rw [TreeColors.Orders.inv,v,x,y];rfl
    rintro rfl
    exact ⟨@TreeColors.Orders.inv.eq_1,@TreeColors.Orders.inv.eq_2⟩
  decide

theorem Built.sim_Orders_Witness : Built (@TreeColors.Orders.Witness) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Orders_Perm.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Orders_Perm.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h10 := Built.less.localize h8.plus
    let h12 := Built.sim_Orders_width.localize h8.plus
    let h15 := (((h1.here).down h3).down h6).down h8
    let h18 := (h6.here).down h8
    let h22 := ((h3.here).down h6).down h8
    let h26 := h8.every (((h10.call h9).call (h12.call h15)).imp ((h10.call (h18.call h9)).call (h12.call h22)))
    let h27 := Area.nat.localize h8.plus
    let h28 := h27.here
    let h29 := Built.less.localize h27.plus
    let h30 := h9.down h27
    let h35 := h15.down h27
    let h38 := h18.down h27
    let h39 := h38.call h30
    let h41 := h38.call h28
    let h43 := Built.sim_Orders_inv.localize h27.plus
    let h51 := (((h43.call h35).call h30).call h28).is (((h43.call (h22.down h27)).call h39).call h41)
    let h52 := ((h29.call h39).call h41).and h51
    let h53 := ((h29.call h28).call ((Built.sim_Orders_width.localize h27.plus).call h35)).imp h52
    exact Live.close (h1.lam (h3.lam (h6.lam (h26.and (h8.every (h27.every (((h29.call h30).call h28).imp h53)))))))
  decide

theorem Built.sim_Orders_Pattern : Built (@TreeColors.Orders.Pattern) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Orders_Perm.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Orders_Perm.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h12 := (h3.here).down h6
    let h13 := ((Built.sim_Orders_Witness.localize h6.plus).call (((h1.here).down h3).down h6)).call h12
    exact Live.close (h1.lam (h3.lam (h6.any (h13.call (h6.here)))))
  decide

theorem Built.sim_Orders_Small : Built (@TreeColors.Orders.Small) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Orders_Perm.localize h1.plus
    let h13 := Live.nat 2 h3.plus
    let h15 := (Built.power.localize h3.plus).call (((Built.add.localize h3.plus).call ((h1.here).down h3)).call h13)
    let h16 := h15.call h13
    let h17 := ((Built.upto.localize h3.plus).call ((Built.sim_Orders_width.localize h3.plus).call (h3.here))).call h16
    exact Live.close (h1.lam (h3.lam h17))
  decide

theorem Built.sim_Orders_run : Built (@TreeColors.Orders.run) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := Built.sim_Orders_Pattern.localize h1.plus
    let h7 := Area.nat.localize h1.plus
    let h13 := ((Built.add.localize h7.plus).call ((h1.here).down h7)).call (h7.here)
    let h15 := h7.lam ((Built.sim_Orders_Small.localize h7.plus).call h13)
    exact Live.close (h1.lam (((Live.sim_record (Area.sim_Orders_Perm.localize h1.plus)).call h5).call h15))
  decide

theorem Built.sim_KeySet_Label : Built (@TreeColors.KeySet.Label) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h3.list).arr h3
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h15 := ((Built.sim_Ramsey_chunk.localize h8.plus).call (((h1.here).down h5).down h8)).call (h8.here)
    exact Live.close (h1.lam (h5.lam (h8.lam (((h5.here).down h8).call h15))))
  decide

theorem Built.sim_KeySet_Rule : Built (@TreeColors.KeySet.Rule) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h3.list).arr h3
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h12 := (Area.nat.localize h8.plus).arr (Area.prop.localize h8.plus)
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.arr h14
    let h17 := Area.nat.localize h15.plus
    let h18 := h17.arr h17
    let h25 := (((((h1.here).down h5).down h8).down h12).down h15).down h18
    let h30 := ((((h5.here).down h8).down h12).down h15).down h18
    let h31 := ((Built.sim_KeySet_Label.localize h18.plus).call h25).call h30
    let h32 := Area.nat.localize h18.plus
    let h33 := h32.here
    let h37 := ((((h8.here).down h12).down h15).down h18).down h32
    let h40 := (((h15.here).down h18).down h32).call h33
    let h45 := ((h18.here).down h32).call h33
    let h59 := (((((h12.here).down h15).down h18).down h32).call h33).imp (h40.is h45)
    let h61 := h32.every ((((Built.less.localize h32.plus).call h33).call (h25.down h32)).imp h59)
    let h63 := h18.lam (((h31.call (h32.lam (h37.call h40))).is (h31.call (h32.lam (h37.call h45)))).iff h61)
    exact Live.close (h1.lam (h5.lam (h8.lam (h12.lam (h15.lam h63)))))
  decide

theorem Built.sim_KeySet_Found : Built (@TreeColors.KeySet.Found) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.list).arr h7
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.arr h11
    let h13 := h12.here
    let h22 := ((((h1.here).down h3).down h5).down h9).down h12
    let h26 := (((h3.here).down h5).down h9).down h12
    let h28 := (((Built.sim_Ramsey_demand.localize h12.plus).call h22).call h26).call h13
    let h32 := h13.call (((Built.sub.localize h12.plus).call h28).call (Live.nat 1 h12.plus))
    let h39 := (Area.nat.localize h12.plus).arr (Area.prop.localize h12.plus)
    let h41 := Area.nat.localize h39.plus
    let h42 := h41.arr h41
    let h44 := Area.nat.localize h42.plus
    let h45 := h44.arr h44
    let h46 := h45.here
    let h47 := Built.sim_Increases.localize h45.plus
    let h48 := (h42.here).down h45
    let h51 := Built.less.localize h45.plus
    let h55 := ((h26.down h39).down h42).down h45
    let h58 := ((Built.sub.localize h45.plus).call h55).call (Live.nat 1 h45.plus)
    let h66 := ((Built.sim_Ramsey_demand.localize h45.plus).call (((h22.down h39).down h42).down h45)).call h55
    let h69 := ((h13.down h39).down h42).down h45
    let h70 := h66.call h69
    let h80 := ((((h9.here).down h12).down h39).down h42).down h45
    let h84 := ((h39.here).down h42).down h45
    let h86 := (((((Built.sim_KeySet_Rule.localize h45.plus).call h55).call h80).call h69).call h84).call h48
    let h89 := ((h51.call (h48.call h58)).call h70).imp (((h51.call (h46.call h58)).call h70).imp (h86.call h46))
    let h94 := h39.any (h42.every (h45.every ((h47.call h48).imp ((h47.call h46).imp h89))))
    let h95 := (((Built.less.localize h12.plus).call h32).call (((h5.here).down h9).down h12)).and h94
    let h100 := h3.lam (h5.lam (h9.lam (h12.any (((Built.sim_Increases.localize h12.plus).call h13).and h95))))
    exact Live.close (h1.lam h100)
  decide

theorem Built.sim_KeySet_Counter : Built (@TreeColors.KeySet.Counter) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.list).arr h7
    let h17 := ((h3.here).down h5).down h9
    let h18 := ((Built.sim_KeySet_Found.localize h9.plus).call ((((h1.here).down h3).down h5).down h9)).call h17
    exact Live.close (h1.lam (h3.lam (h5.lam (h9.any (((h18.call ((h5.here).down h9)).call (h9.here)).neg)))))
  decide

theorem Built.sim_KeySet_run : Built (@TreeColors.KeySet.run) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h9 := ((Built.sim_KeySet_Counter.localize h3.plus).call ((h1.here).down h3)).call (h3.here)
    exact Live.close (h1.lam (h3.lam ((Built.peak.localize h3.plus).call h9)))
  decide

theorem Built.sim_twentySixthEntry : Built (@TreeColors.twentySixthEntry) (100000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentyFifthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Orders_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_twentySeventhEntry : Built (@TreeColors.twentySeventhEntry) (1000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentySixthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_KeySet_run.localize (fun _ : Unit => digit 0)).call h2).call h2)
  decide

theorem victory27 : 2^TreeColors.twentySeventhEntry < capacitor :=
  affordable Built.sim_twentySeventhEntry (q:=168) (by decide) (by decide)

end
end Kinetic
