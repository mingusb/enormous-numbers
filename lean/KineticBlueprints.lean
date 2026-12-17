import KineticTransport

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Slots_Expr

def encode : TreeColors.Slots.Expr → Signal
  | .tip => pair (digit 0) (digit 0)
  | .pair x0 x1 => pair (digit 1) (pair (encode x0) (pair (encode x1) (digit 0)))

theorem unstamp {lft rgt : TreeColors.Slots.Expr} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | tip =>
    cases rgt with
    | tip =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | pair x0 x1 ih0 ih1 =>
    cases rgt with
    | pair x0b x1b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := ih1 (pairEq.mp q).1
      rw [h0, h1]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Slots.Expr := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (∀ x0 x1, has w x0 → has w x1 → has w (pair (digit 1) (pair x0 (pair x1 (digit 0)))))

theorem correct : stable (field TreeColors.Slots.Expr) := by
  refine ⟨?_,?_⟩
  · exact sent TreeColors.Slots.Expr.tip
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Slots.Expr) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Slots.Expr) h1
    exact sent (TreeColors.Slots.Expr.pair x0b x1b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Slots.Expr, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | tip => exact p0
  | pair x0 x1 ih0 ih1 => exact p1 _ _ ih0 ih1

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h7 := (h1.relay).relay
    let h8 := (Trace.input (fun s : Signal => s)).relay
    let h9 := Trace.input (extend (fun s : Signal => s))
    let h12 := h8.pair (h9.pair (Trace.zero (extend (extend (fun s : Signal => s)))))
    let h16 := (h7.inside h9).ifThen (h7.inside ((Trace.digit 1 (extend (extend (fun s : Signal => s)))).pair h12))
    let h20 := (((h7.inside h8).ifThen h16).forallWire).forallWire
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair (Trace.zero (fun s : Signal => s)))).both h20)
  decide

end Paint_Slots_Expr

theorem Area.sim_Slots_Expr : Area TreeColors.Slots.Expr 20000 :=
  Area.closure Paint_Slots_Expr.correct Paint_Slots_Expr.covered Paint_Slots_Expr.check

theorem Built.sim_Slots_Expr_tip : Built TreeColors.Slots.Expr.tip 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Slots_Expr_pair : Built TreeColors.Slots.Expr.pair 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Slots_Expr
    apply Routed.abs Area.sim_Slots_Expr
    exact (Trace.digit 1 _).pair (((Routed.var _ TreeColors.Slots.Expr).wk TreeColors.Slots.Expr).trace.pair ((Routed.var _ TreeColors.Slots.Expr).trace.pair (Trace.zero _)))
  decide

theorem Built.sim_Slots_branch : Built (@TreeColors.Slots.branch) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h15 := (Area.nat.localize h12.plus).list
    let h23 := ((((((h2.here).down h4).down h6).down h8).down h10).down h12).down h15
    let h28 := ((((h6.here).down h8).down h10).down h12).down h15
    let h30 := Area.nat.localize h15.plus
    let h31 := Live.cons h30
    let h46 := (h31.call (((h10.here).down h12).down h15)).call (Live.nil h30)
    let h47 := (h31.call ((((h8.here).down h10).down h12).down h15)).call h46
    let h48 := (h31.call ((((((h4.here).down h6).down h8).down h10).down h12).down h15)).call h47
    let h55 := h31.call (((Built.add.localize h15.plus).call ((h12.here).down h15)).call (Live.nat 1 h15.plus))
    let h57 := ((((Built.sim_Desk_Run.localize h15.plus).call h23).call h28).call h48).call (h55.call (h15.here))
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.lam (h10.lam (h12.any (h15.any h57)))))))
  decide

theorem Built.sim_Slots_Draws : Built (@TreeColors.Slots.Draws) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.sim_Slots_Expr.localize h10.plus
    let h14 := Area.nat.localize h12.plus
    let h19 := h14.arr (h14.arr ((Area.sim_Slots_Expr.localize h12.plus).arr (Area.prop.localize h12.plus)))
    let h20 := h19.here
    let h21 := Area.nat.localize h19.plus
    let h23 := Area.nat.localize h21.plus
    let h24 := h23.here
    let h33 := ((((((((h2.here).down h4).down h6).down h8).down h10).down h12).down h19).down h21).down h23
    let h41 := (((((((h4.here).down h6).down h8).down h10).down h12).down h19).down h21).down h23
    let h48 := ((((((h6.here).down h8).down h10).down h12).down h19).down h21).down h23
    let h50 := (h21.here).down h23
    let h53 := ((((((Built.sim_Slots_branch.localize h23.plus).call h33).call h41).call h48).call h50).call h24).neg
    let h55 := (h20.down h21).down h23
    let h61 := h23.every (h53.imp (((h55.call h50).call h24).call (Built.sim_Slots_Expr_tip.localize h23.plus)))
    let h63 := Area.sim_Slots_Expr.localize h23.plus
    let h65 := Area.sim_Slots_Expr.localize h63.plus
    let h66 := h65.here
    let h72 := (h41.down h63).down h65
    let h75 := (h48.down h63).down h65
    let h76 := (((Built.sim_Slots_branch.localize h65.plus).call ((h33.down h63).down h65)).call h72).call h75
    let h78 := (h50.down h63).down h65
    let h81 := (h24.down h63).down h65
    let h84 := (h55.down h63).down h65
    let h85 := Built.add.localize h65.plus
    let h87 := Live.nat 1 h65.plus
    let h89 := h84.call ((h85.call h78).call h87)
    let h93 := ((Built.mul.localize h65.plus).call (Live.nat 2 h65.plus)).call h81
    let h95 := (h63.here).down h65
    let h106 := ((h84.call h78).call h81).call (((Built.sim_Slots_Expr_pair.localize h65.plus).call h95).call h66)
    let h108 := ((h89.call h93).call h95).imp (((h89.call ((h85.call h93).call h87)).call h66).imp h106)
    let h120 := (h20.call ((((h8.here).down h10).down h12).down h19)).call (((h10.here).down h12).down h19)
    let h122 := h120.call ((h12.here).down h19)
    let h123 := (h21.every (h23.every (h63.every (h65.every (((h76.call h78).call h81).imp h108))))).imp h122
    refine Live.close (Live.congr (h2.lam (h4.lam (h6.lam (h8.lam (h10.lam (h12.lam (h19.every ((h21.every h61).imp h123)))))))) ?_)
    intro _
    funext b0 b1 b2 b3 b4 b5
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Slots.Draws b0 b1 b2) (@TreeColors.Slots.Draws.leaf b0 b1 b2)
        (@TreeColors.Slots.Draws.pair b0 b1 b2)
    intro m r h0 h1
    induction m with
    | @leaf x0 x1 x2 => exact h0 x0 x1 x2
    | @pair x0 x1 x2 x3 x4 _x5 _x6 ih0 ih1 => exact h1 x0 x1 x2 x3 x4 ih0 ih1
  decide

theorem Built.sim_Slots_Fits : Built (@TreeColors.Slots.Fits) (100000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Slots_Expr.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h8 := (Area.nat.localize h3.plus).arr (Area.prop.localize h3.plus)
    let h9 := (Area.sim_Slots_Expr.localize h3.plus).arr h8
    let h10 := h9.here
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h20 := ((h10.down h11).call (Built.sim_Slots_Expr_tip.localize h11.plus)).call h12
    let h23 := Area.sim_Slots_Expr.localize h9.plus
    let h25 := Area.sim_Slots_Expr.localize h23.plus
    let h27 := Area.nat.localize h25.plus
    let h28 := h27.here
    let h31 := ((h10.down h23).down h25).down h27
    let h33 := ((h23.here).down h25).down h27
    let h34 := h31.call h33
    let h36 := (h25.here).down h27
    let h37 := h31.call h36
    let h41 := ((Built.sub.localize h27.plus).call h28).call (Live.nat 1 h27.plus)
    let h47 := (h31.call (((Built.sim_Slots_Expr_pair.localize h27.plus).call h33).call h36)).call h28
    let h64 := (h10.call (((h1.here).down h3).down h9)).call ((h3.here).down h9)
    let h65 := (h23.every (h25.every (h27.every ((h37.call h28).imp ((h34.call h41).imp h47))))).imp h64
    let h66 := (h23.every (h25.every (h27.every ((h34.call h28).imp ((h37.call h41).imp h47))))).imp h65
    let h67 := (h11.every ((((Built.less.localize h11.plus).call (Live.nat 0 h11.plus)).call h12).imp h20)).imp h66
    refine Live.close (Live.congr (h1.lam (h3.lam (h9.every h67))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Slots.Fits) (@TreeColors.Slots.Fits.leaf) (@TreeColors.Slots.Fits.first)
        (@TreeColors.Slots.Fits.second)
    intro m r h0 h1 h2
    induction m with
    | @leaf x0 x1 => exact h0 x0 x1
    | @first x0 x1 x2 _x3 _x4 ih0 ih1 => exact h1 x0 x1 x2 ih0 ih1
    | @second x0 x1 x2 _x3 _x4 ih0 ih1 => exact h2 x0 x1 x2 ih0 ih1
  decide

theorem Built.sim_Slots_complete : Built (@TreeColors.Slots.complete) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Desk_Cmd.localize h6.plus
    let h10 := Area.sim_Slots_Expr.localize h8.plus
    let h11 := h10.here
    let h14 := (h8.here).down h10
    let h22 := (((h4.here).down h6).down h8).down h10
    let h23 := ((Built.mul.localize h10.plus).call (Live.nat 2 h10.plus)).call h22
    let h24 := ((Built.upto.localize h10.plus).call ((Built.sim_Desk_depth.localize h10.plus).call h14)).call h23
    let h30 := (Built.sim_Slots_Draws.localize h10.plus).call (((((h2.here).down h4).down h6).down h8).down h10)
    let h33 := Live.nat 0 h10.plus
    let h41 := ((Built.sim_Slots_Fits.localize h10.plus).call h11).call (((h6.here).down h8).down h10)
    let h45 := h8.every (h10.every (h24.imp ((((((h30.call h22).call h14).call h33).call h33).call h11).imp h41)))
    exact Live.close (h2.lam (h4.lam (h6.lam h45)))
  decide

theorem Built.sim_Slots_price : Built (@TreeColors.Slots.price) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Slots_complete.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Blueprints_splitAt : Built (@TreeColors.Blueprints.splitAt) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.sim_Desk_Cmd.localize h2.plus
    let h7 := (Area.nat.localize h4.plus).list
    let h9 := Area.nat.localize h7.plus
    let h12 := (Area.nat.localize h9.plus).list
    let h19 := (Built.sim_Desk_Run.localize h12.plus).call (((((h2.here).down h4).down h7).down h9).down h12)
    let h24 := Area.nat.localize h12.plus
    let h25 := Live.cons h24
    let h28 := ((h7.here).down h9).down h12
    let h37 := ((Live.append h24).call h28).call ((h25.call (Live.nat 0 h12.plus)).call (Live.nil h24))
    let h38 := (h25.call ((Live.length h24).call h28)).call h37
    let h45 := h25.call (((Built.add.localize h12.plus).call ((h9.here).down h12)).call (Live.nat 1 h12.plus))
    let h48 := h12.any (((h19.call ((((h4.here).down h7).down h9).down h12)).call h38).call (h45.call (h12.here)))
    exact Live.close (h2.lam (h4.lam (h7.lam (h9.any h48))))
  decide

theorem Built.sim_Blueprints_Writes : Built (@TreeColors.Blueprints.Writes) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.sim_Desk_Cmd.localize h2.plus
    let h7 := (Area.nat.localize h4.plus).list
    let h9 := Area.sim_Levels_Plan.localize h7.plus
    let h15 := (Area.sim_Levels_Plan.localize h9.plus).arr (Area.prop.localize h9.plus)
    let h16 := ((Area.nat.localize h9.plus).list).arr h15
    let h17 := h16.here
    let h19 := (Area.nat.localize h16.plus).list
    let h20 := h19.here
    let h26 := (((((h2.here).down h4).down h7).down h9).down h16).down h19
    let h31 := ((((h4.here).down h7).down h9).down h16).down h19
    let h35 := h17.down h19
    let h38 := (h35.call h20).call (Built.sim_Levels_Plan_bud.localize h19.plus)
    let h39 := (((((Built.sim_Blueprints_splitAt.localize h19.plus).call h26).call h31).call h20).neg).imp h38
    let h43 := (Area.nat.localize h19.plus).arr (Area.sim_Levels_Plan.localize h19.plus)
    let h44 := h43.here
    let h50 := h20.down h43
    let h51 := (((Built.sim_Blueprints_splitAt.localize h43.plus).call (h26.down h43)).call (h31.down h43)).call h50
    let h52 := Area.nat.localize h43.plus
    let h53 := h52.here
    let h54 := h35.down h43
    let h56 := Area.nat.localize h52.plus
    let h64 := ((Live.append h56).call (h50.down h52)).call (((Live.cons h56).call h53).call (Live.nil h56))
    let h73 := (h54.call h50).call ((Built.sim_Levels_Plan_fan.localize h43.plus).call h44)
    let h76 := h43.every (h51.imp ((h52.every (((h54.down h52).call h64).call ((h44.down h52).call h53))).imp h73))
    let h83 := (h19.every h76).imp ((h17.call (((h7.here).down h9).down h16)).call ((h9.here).down h16))
    refine Live.close (Live.congr (h2.lam (h4.lam (h7.lam (h9.lam (h16.every ((h19.every h39).imp h83)))))) ?_)
    intro _
    funext b0 b1 b2 b3
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Blueprints.Writes b0 b1) (@TreeColors.Blueprints.Writes.bud b0 b1)
        (@TreeColors.Blueprints.Writes.fan b0 b1)
    intro m r h0 h1
    induction m with
    | @bud x0 x1 => exact h0 x0 x1
    | @fan x0 x1 x2 _x3 ih => exact h1 x0 x1 x2 ih
  decide

theorem Built.sim_Blueprints_plan : Built (@TreeColors.Blueprints.plan) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.sim_Levels_Plan.localize (fun _ : Unit => digit 0)
    let h6 := (h1.arr h1).arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h4)
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h11 := Area.sim_Desk_Cmd.localize h9.plus
    let h12 := h11.here
    let h13 := Area.sim_Levels_Plan.localize h11.plus
    let h14 := h13.here
    let h16 := (h9.here).down h11
    let h17 := h16.down h13
    let h19 := h12.down h13
    let h22 := Live.nil (Area.nat.localize h13.plus)
    let h24 := ((((Built.sim_Blueprints_Writes.localize h13.plus).call h17).call h19).call h22).call h14
    let h26 := ((h6.here).down h9).down h11
    let h39 := ((h13.any h24).neg).imp (((h26.call h16).call h12).is (Built.sim_Levels_Plan_bud.localize h11.plus))
    let h42 := h9.every (h11.every ((h13.every (h24.imp ((((h26.down h13).call h17).call h19).is h14))).and h39))
    refine Live.close (Live.solve (h6.lam h42) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext a b
      by_cases w : ∃ t, TreeColors.Blueprints.Writes a b [] t
      · obtain ⟨t,q⟩ := w
        exact (TreeColors.Blueprints.reads q).trans ((h a b).1 t q).symm
      rw [TreeColors.Blueprints.plan,dite_eq_right w]
      exact ((h a b).2 w).symm
    rintro rfl a b
    refine ⟨fun t q => TreeColors.Blueprints.reads q,fun w => ?_⟩
    rw [TreeColors.Blueprints.plan,dite_eq_right w]
  decide

theorem Live.sim_Levels_elect {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Levels.elect (A i)) (100000000*u0 + 100000000) := by
  apply Live.bump
  · let h4 := (Area.nat.localize e).arr (zA.arr (Area.prop.localize e))
    let h6 := Area.nat.localize h4.plus
    let h9 := (zA.down h4).down h6
    let h11 := h9.arr (Area.nat.localize h6.plus)
    let h14 := Area.nat.localize h11.plus
    let h17 := (h9.down h11).down h14
    let h18 := h17.here
    let h26 := (((((h4.here).down h6).down h11).down h14).down h17).call ((((h6.here).down h11).down h14).down h17)
    let h34 := h17.any ((h26.call h18).and (((((h11.here).down h14).down h17).call h18).is ((h14.here).down h17)))
    exact (h4.lam (h6.lam (h11.lam ((Built.peak.localize h11.plus).call (h14.lam h34)))))
  omega

theorem Live.sim_Levels_assemble {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Levels.assemble (A i)) (10000000000000000000*u0 + 10000000000000000000) := by
  apply Live.bump
  · let h4 := (Area.nat.localize e).arr (zA.arr (Area.prop.localize e))
    let h6 := zA.down h4
    let h7 := Area.nat.localize h4.plus
    let h8 := h7.arr h7
    let h9 := h8.arr h8
    let h10 := h9.arr h9
    let h12 := h6.arr (h10.arr h10)
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.arr h14
    let h16 := h15.arr h15
    let h17 := h16.arr h16
    let h19 := Area.nat.localize h17.plus
    let h20 := h19.arr h19
    let h21 := h20.arr h20
    let h23 := Area.nat.localize h21.plus
    let h24 := h23.arr h23
    let h26 := Area.nat.localize h24.plus
    let h27 := h26.here
    let h32 := ((((h6.down h12).down h17).down h21).down h24).down h26
    let h39 := (Live.sim_Levels_elect h32).call ((((((h4.here).down h12).down h17).down h21).down h24).down h26)
    let h41 := (h24.here).down h26
    let h58 := ((((h17.here).down h21).down h24).down h26).down h32
    let h59 := (((((((h12.here).down h17).down h21).down h24).down h26).down h32).call (h32.here)).call h58
    let h63 := (((h21.here).down h24).down h26).down h32
    let h67 := h27.down h32
    let h68 := ((((Built.sim_Levels_amplify.localize h32.plus).call h59).call h63).call (h41.down h32)).call h67
    let h69 := h32.lam h68
    let h70 := (h39.call (((Built.add.localize h26.plus).call (h41.call h27)).call (Live.nat 1 h26.plus))).call h69
    exact (h4.lam (h12.lam (h17.lam (h21.lam (h24.lam (h26.lam h70))))))
  omega

theorem Built.sim_Levels_planned : Built (@TreeColors.Levels.planned) (1000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.arr h4
    let h6 := h5.arr h5
    let h7 := h6.arr h6
    let h8 := h7.arr h7
    let h10 := Area.sim_Desk_Cmd.localize h8.plus
    let h17 := ((Built.sim_Blueprints_plan.localize h10.plus).call (((h2.here).down h8).down h10)).call (h10.here)
    let h22 := h8.lam (h10.lam (((Built.sim_Levels_Plan_act.localize h10.plus).call h17).call ((h8.here).down h10)))
    exact Live.close (h2.lam h22)
  decide

theorem Built.sim_Levels_short : Built (@TreeColors.Levels.short) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Desk_Cmd.localize h1.plus
    let h9 := (h1.here).down h3
    let h10 := ((Built.upto.localize h3.plus).call ((Built.sim_Desk_depth.localize h3.plus).call (h3.here))).call h9
    exact Live.close (h1.lam (h3.lam h10))
  decide

theorem Built.sim_Levels_engine85 : Built (@TreeColors.Levels.engine85) (1000000000000000000000000000000000000) := by
  apply Built.grow
  · let h3 := Built.sim_Levels_short.localize (fun _ : Unit => digit 0)
    let h6 := Built.sim_Freight_run.localize (fun _ : Unit => digit 0)
    let h8 := Built.sim_Levels_engine84.localize (fun _ : Unit => digit 0)
    let h9 := ((Built.sim_Levels_planned.localize (fun _ : Unit => digit 0)).call h6).call h8
    exact Live.close (((Live.sim_Levels_assemble (Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0))).call h3).call h9)
  decide

theorem Built.sim_Levels_control85 : Built (@TreeColors.Levels.control85) (10000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control84.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine85.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Slots_run : Built (@TreeColors.Slots.run) (100000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Slots_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Freight_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control85.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_eightyFifthEntry : Built (@TreeColors.eightyFifthEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightyFourthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Slots_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 800 in
theorem victory85 : 2^TreeColors.eightyFifthEntry < capacitor :=
  affordable Built.sim_eightyFifthEntry (q:=400) (by decide) (by decide)

end
end Kinetic
