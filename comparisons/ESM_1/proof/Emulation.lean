import Lamps


/- KineticIncidence -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem Built.sim_OpenSet_same : Built (@TreeColors.OpenSet.same) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (h1.arr h1).arr (Area.prop.localize (fun _ : Unit => digit 0))
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.arr h12
    let h14 := h13.here
    let h15 := Built.sim_Increases.localize h13.plus
    let h16 := (h10.here).down h13
    let h21 := (((h4.here).down h7).down h10).down h13
    let h22 := Area.nat.localize h13.plus
    let h23 := h22.here
    let h26 := (((h7.here).down h10).down h13).down h22
    let h36 := h21.call (h22.lam (h26.call ((h14.down h22).call h23)))
    let h38 := (h15.call h14).imp ((h21.call (h22.lam (h26.call ((h16.down h22).call h23)))).iff h36)
    exact Live.close (h4.lam (h7.lam (h10.every (h13.every ((h15.call h16).imp h38)))))
  decide
end
end Kinetic

/- KineticEcho -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem Built.sim_Echo_visit : Built (@TreeColors.Echo.visit) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := Area.prop.localize (fun _ : Unit => digit 0)
    let h7 := h1.arr ((h1.arr h2).arr ((h1.arr h1).arr h2))
    let h11 := (Area.nat.localize h7.plus).arr (Area.prop.localize h7.plus)
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.arr h13
    let h15 := h14.here
    let h17 := ((h7.here).down h11).down h14
    let h18 := Live.nat 0 h14.plus
    let h20 := (h11.here).down h14
    let h27 := Area.nat.localize h14.plus
    let h28 := h27.here
    let h29 := h17.down h27
    let h32 := h20.down h27
    let h34 := h15.down h27
    let h36 := Area.nat.localize h27.plus
    let h38 := Area.nat.localize h36.plus
    let h39 := h38.here
    let h49 := Area.nat.localize h38.plus
    let h54 := Built.add.localize h49.plus
    let h56 := (h34.down h36).down h38
    let h64 := (h54.call ((h56.down h49).call ((h54.call (h39.down h49)).call (Live.nat 2 h49.plus)))).call (h49.here)
    let h66 := h49.lam ((((h32.down h36).down h38).down h49).call h64)
    let h68 := ((((h29.down h36).down h38).call ((h28.down h36).down h38)).call h66).call h56
    let h71 := h36.every (h38.any ((((Built.upto.localize h38.plus).call ((h36.here).down h38)).call h39).and h68))
    let h75 := h11.every (h14.every (h27.every ((((h29.call (h28.succ)).call h32).call h34).is h71)))
    refine Live.close (Live.solve (h7.lam ((h11.every (h14.every ((((h17.call h18).call h20).call h15).is (h20.call h18)))).and h75)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m a1 a2
      induction m generalizing a1 a2 with
      | zero => rw [TreeColors.Echo.visit.eq_1,t0]
      | succ m ih => rw [TreeColors.Echo.visit.eq_2,t1];simp only [ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Echo.visit.eq_1,@TreeColors.Echo.visit.eq_2⟩
  decide

theorem Built.sim_Echo_test : Built (@TreeColors.Echo.test) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Scan_Box.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h10 := h9.here
    let h13 := ((h4.here).down h6).down h9
    let h15 := Area.nat.localize h9.plus
    let h17 := Area.nat.localize h15.plus
    let h18 := h17.here
    let h19 := Built.sim_Machine_Eval.localize h17.plus
    let h23 := (((h6.here).down h9).down h15).down h17
    let h27 := (Built.sim_Scan_Box_e.localize h17.plus).call h23
    let h30 := (h13.down h15).down h17
    let h33 := (h10.down h15).down h17
    let h34 := Live.nat 0 h17.plus
    let h35 := h33.call h34
    let h36 := (((h19.call ((Built.sim_Scan_Box_p.localize h17.plus).call h23)).call h27).call h30).call h35
    let h43 := (Built.sim_Scan_Box_d.localize h17.plus).call h23
    let h50 := ((((((h2.here).down h4).down h6).down h9).down h15).down h17).call h18
    let h53 := h33.call (Live.nat 1 h17.plus)
    let h54 := (((h19.call ((Built.sim_Scan_Box_q.localize h17.plus).call h23)).call h43).call h50).call h53
    let h60 := h15.lam (h17.any (((h36.call h34).call h18).and ((h54.call ((h15.here).down h17)).call h34)))
    let h65 := h4.lam (h6.lam (h9.lam ((((Built.sim_Echo_visit.localize h9.plus).call h13).call h60).call h10)))
    exact Live.close (h2.lam h65)
  decide

theorem Built.sim_Echo_valid : Built (@TreeColors.Echo.valid) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.here
    let h11 := Area.sim_Scan_Box.localize h7.plus
    let h12 := h11.here
    let h15 := ((h4.here).down h7).down h11
    let h24 := ((Built.sim_Echo_test.localize h11.plus).call ((((h2.here).down h4).down h7).down h11)).call h15
    let h28 := ((Built.sim_OpenSet_same.localize h11.plus).call (h24.call h12)).call (h8.down h11)
    let h30 := h11.every ((((Built.sim_Scan_Size.localize h11.plus).call h15).call h12).imp h28)
    exact Live.close (h2.lam (h4.lam (h7.lam (((Built.sim_Increases.localize h7.plus).call h8).and h30))))
  decide

theorem Built.sim_Echo_least : Built (@TreeColors.Echo.least) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h7 := Area.nat.localize h4.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.here
    let h18 := ((h4.here).down h7).down h10
    let h19 := ((Built.sim_Echo_valid.localize h10.plus).call ((((h2.here).down h4).down h7).down h10)).call h18
    let h27 := h7.lam (h10.any ((h19.call h11).and ((h11.call (Live.nat 1 h10.plus)).is ((h7.here).down h10))))
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h27)))
  decide

theorem Built.sim_Echo_series : Built (@TreeColors.Echo.series) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h8 := h7.here
    let h11 := h4.down h7
    let h18 := h7.every ((h11.call (h8.succ)).is ((Built.sim_Echo_least.localize h7.plus).call (h11.call h8)))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is (h7.lam h8)).and h18)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Echo.series.eq_1,t0];rfl
      | succ m ih => rw [TreeColors.Echo.series.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Echo.series.eq_1,@TreeColors.Echo.series.eq_2⟩
  decide

theorem Built.sim_Echo_result : Built (@TreeColors.Echo.result) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h7 := ((Built.add.localize h1.plus).call h2).call (Live.nat 1 h1.plus)
    exact Live.close (h1.lam (((Built.sim_Echo_series.localize h1.plus).call h7).call h2))
  decide
namespace Paint_CircuitTowers_Peg

def encode : TreeColors.CircuitTowers.Peg → Signal
  | .red => pair (digit 0) (digit 0)
  | .blue => pair (digit 1) (digit 0)
  | .gold => pair (digit 2) (digit 0)

theorem unstamp {lft rgt : TreeColors.CircuitTowers.Peg} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | red =>
    cases rgt with
    | red =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | blue =>
    cases rgt with
    | blue =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | gold =>
    cases rgt with
    | gold =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.CircuitTowers.Peg := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (has w (pair (digit 1) (digit 0))) ∧
  (has w (pair (digit 2) (digit 0)))

theorem correct : stable (field TreeColors.CircuitTowers.Peg) := by
  refine ⟨?_,?_,?_⟩
  · exact sent TreeColors.CircuitTowers.Peg.red
  · exact sent TreeColors.CircuitTowers.Peg.blue
  · exact sent TreeColors.CircuitTowers.Peg.gold

theorem covered : ∀ w, stable w → ∀ val : TreeColors.CircuitTowers.Peg, has w (send val) := by
  rintro w ⟨p0,p1,p2⟩ val
  induction val with
  | red => exact p0
  | blue => exact p1
  | gold => exact p2

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h2 := Trace.zero (fun s : Signal => s)
    let h8 := h1.inside ((Trace.digit 2 (fun s : Signal => s)).pair h2)
    let h9 := (h1.inside ((Trace.digit 1 (fun s : Signal => s)).pair h2)).both h8
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair h2)).both h9)
  decide
end Paint_CircuitTowers_Peg

theorem Area.sim_CircuitTowers_Peg : Area TreeColors.CircuitTowers.Peg 20000 :=
  Area.closure Paint_CircuitTowers_Peg.correct Paint_CircuitTowers_Peg.covered Paint_CircuitTowers_Peg.check

theorem Built.sim_CircuitTowers_Peg_red : Built TreeColors.CircuitTowers.Peg.red 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_CircuitTowers_Peg_blue : Built TreeColors.CircuitTowers.Peg.blue 10000000 := by
  apply Built.grow
  · exact (Trace.digit 1 _).pair (Trace.zero _)
  decide

theorem Built.sim_CircuitTowers_Peg_gold : Built TreeColors.CircuitTowers.Peg.gold 10000000 := by
  apply Built.grow
  · exact (Trace.digit 2 _).pair (Trace.zero _)
  decide

theorem Built.sim_CircuitTowers_next : Built (@TreeColors.CircuitTowers.next) (1000000000) := by
  apply Built.grow
  · let h1 := Area.sim_CircuitTowers_Peg.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.here
    let h4 := Built.sim_CircuitTowers_Peg_red.localize h2.plus
    let h6 := Built.sim_CircuitTowers_Peg_blue.localize h2.plus
    let h9 := Built.sim_CircuitTowers_Peg_gold.localize h2.plus
    refine Live.close (Live.solve (h2.lam (((h3.call h4).is h6).and (((h3.call h6).is h9).and ((h3.call h9).is h4)))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨z0,z1,z2⟩
      funext val
      induction val with
      | red => rw [TreeColors.CircuitTowers.next.eq_1, z0]
      | blue => rw [TreeColors.CircuitTowers.next.eq_2, z1]
      | gold => rw [TreeColors.CircuitTowers.next.eq_3, z2]
    rintro rfl
    exact ⟨@TreeColors.CircuitTowers.next.eq_1,@TreeColors.CircuitTowers.next.eq_2,@TreeColors.CircuitTowers.next.eq_3⟩
  decide

theorem Built.sim_CircuitTowers_back : Built (@TreeColors.CircuitTowers.back) (10000000000) := by
  apply Built.grow
  · let h1 := Area.sim_CircuitTowers_Peg.localize (fun _ : Unit => digit 0)
    let h3 := Built.sim_CircuitTowers_next.localize h1.plus
    exact Live.close (h1.lam (h3.call (h3.call (h1.here))))
  decide

theorem Built.sim_CircuitTowers_stack : Built (@TreeColors.CircuitTowers.stack) (100000000000) := by
  apply Built.grow
  · let h1 := Area.sim_CircuitTowers_Peg.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h9 := ((Live.replicate (Area.sim_CircuitTowers_Peg.localize h3.plus)).call (h3.here)).call ((h1.here).down h3)
    exact Live.close (h1.lam (h3.lam h9))
  decide

theorem Built.sim_CircuitTowers_Move : Built (@TreeColors.CircuitTowers.Move) (10000000000000) := by
  apply Built.grow
  · let h2 := (Area.sim_CircuitTowers_Peg.localize (fun _ : Unit => digit 0)).list
    let h5 := (Area.sim_CircuitTowers_Peg.localize h2.plus).list
    let h8 := (Area.sim_CircuitTowers_Peg.localize h5.plus).list
    let h11 := h8.arr (h8.arr (Area.prop.localize h5.plus))
    let h12 := h11.here
    let h13 := Area.sim_CircuitTowers_Peg.localize h11.plus
    let h14 := h13.list
    let h17 := (Area.sim_CircuitTowers_Peg.localize h14.plus).list
    let h19 := Area.sim_CircuitTowers_Peg.localize h17.plus
    let h23 := ((h12.down h14).down h17).down h19
    let h25 := ((h14.here).down h17).down h19
    let h27 := (h17.here).down h19
    let h31 := (Live.cons (Area.sim_CircuitTowers_Peg.localize h19.plus)).call (h19.here)
    let h38 := h17.every (h19.every (((h23.call h25).call h27).imp ((h23.call (h31.call h25)).call (h31.call h27))))
    let h41 := Area.nat.localize h13.plus
    let h46 := Live.cons (Area.sim_CircuitTowers_Peg.localize h41.plus)
    let h47 := (h13.here).down h41
    let h51 := (Built.sim_CircuitTowers_back.localize h41.plus).call h47
    let h53 := ((Built.sim_CircuitTowers_stack.localize h41.plus).call h51).call (h41.here)
    let h59 := (h46.call ((Built.sim_CircuitTowers_next.localize h41.plus).call h47)).call h53
    let h67 := (h12.call (((h2.here).down h5).down h11)).call ((h5.here).down h11)
    let h68 := (h13.every (h41.every ((((h12.down h13).down h41).call ((h46.call h47).call h53)).call h59))).imp h67
    refine Live.close (Live.congr (h2.lam (h5.lam (h11.every ((h14.every h38).imp h68)))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.CircuitTowers.Move) (@TreeColors.CircuitTowers.Move.small)
        (@TreeColors.CircuitTowers.Move.turn)
    intro m r h0 h1
    induction m with
    | @small x0 x1 x2 _x3 ih0 => exact h0 x0 x1 x2 ih0
    | @turn x0 x1 => exact h1 x0 x1
  decide

theorem Built.sim_CircuitTowers_distance : Built (@TreeColors.CircuitTowers.distance) (1000000000000000000000) := by
  apply Built.grow
  · let h2 := (Area.sim_CircuitTowers_Peg.localize (fun _ : Unit => digit 0)).list
    let h4 := Area.sim_CircuitTowers_Peg.localize h2.plus
    let h7 := Area.nat.localize h4.plus
    let h9 := Area.sim_CircuitTowers_Peg.localize h7.plus
    let h14 := ((Live.sim_Rewrite_Path (h9.list)).call (Built.sim_CircuitTowers_Move.localize h7.plus)).call (h7.here)
    let h16 := ((h2.here).down h4).down h7
    let h22 := (Live.length h9).call h16
    let h23 := ((Built.sim_CircuitTowers_stack.localize h7.plus).call ((h4.here).down h7)).call h22
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call (h7.lam ((h14.call h16).call h23)))))
  decide

theorem Built.sim_CircuitTowers_moves : Built (@TreeColors.CircuitTowers.moves) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Built.sim_CircuitTowers_stack.localize h1.plus).call (Built.sim_CircuitTowers_Peg_red.localize h1.plus)
    let h9 := h6.call ((Built.sim_Echo_result.localize h1.plus).call (h1.here))
    let h11 := Built.sim_CircuitTowers_Peg_gold.localize h1.plus
    exact Live.close (h1.lam (((Built.sim_CircuitTowers_distance.localize h1.plus).call h9).call h11))
  decide
end
end Kinetic

/- KineticMachinesII -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Paint_Desk_Cmd

def encode : TreeColors.Desk.Cmd → Signal
  | .reset => pair (digit 0) (digit 0)
  | .ask => pair (digit 1) (digit 0)
  | .inc => pair (digit 2) (digit 0)
  | .dec => pair (digit 3) (digit 0)
  | .dup => pair (digit 4) (digit 0)
  | .del => pair (digit 5) (digit 0)
  | .swap => pair (digit 6) (digit 0)
  | .sub => pair (digit 7) (digit 0)
  | .seq x0 x1 => pair (digit 8) (pair (encode x0) (pair (encode x1) (digit 0)))
  | .call x0 => pair (digit 9) (pair (encode x0) (digit 0))
  | .loop x0 => pair (digit 10) (pair (encode x0) (digit 0))

theorem unstamp {lft rgt : TreeColors.Desk.Cmd} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | reset =>
    cases rgt with
    | reset =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | ask =>
    cases rgt with
    | ask =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | inc =>
    cases rgt with
    | inc =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | dec =>
    cases rgt with
    | dec =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | dup =>
    cases rgt with
    | dup =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | del =>
    cases rgt with
    | del =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | swap =>
    cases rgt with
    | swap =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | sub =>
    cases rgt with
    | sub =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | seq x0 x1 ih0 ih1 =>
    cases rgt with
    | seq x0b x1b =>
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
  | call x0 ih0 =>
    cases rgt with
    | call x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | loop x0 ih0 =>
    cases rgt with
    | loop x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Desk.Cmd := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (has w (pair (digit 1) (digit 0))) ∧
  (has w (pair (digit 2) (digit 0))) ∧
  (has w (pair (digit 3) (digit 0))) ∧
  (has w (pair (digit 4) (digit 0))) ∧
  (has w (pair (digit 5) (digit 0))) ∧
  (has w (pair (digit 6) (digit 0))) ∧
  (has w (pair (digit 7) (digit 0))) ∧
  (∀ x0 x1, has w x0 → has w x1 → has w (pair (digit 8) (pair x0 (pair x1 (digit 0))))) ∧
  (∀ x0, has w x0 → has w (pair (digit 9) (pair x0 (digit 0)))) ∧
  (∀ x0, has w x0 → has w (pair (digit 10) (pair x0 (digit 0))))

theorem correct : stable (field TreeColors.Desk.Cmd) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact sent TreeColors.Desk.Cmd.reset
  · exact sent TreeColors.Desk.Cmd.ask
  · exact sent TreeColors.Desk.Cmd.inc
  · exact sent TreeColors.Desk.Cmd.dec
  · exact sent TreeColors.Desk.Cmd.dup
  · exact sent TreeColors.Desk.Cmd.del
  · exact sent TreeColors.Desk.Cmd.swap
  · exact sent TreeColors.Desk.Cmd.sub
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Desk.Cmd) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Desk.Cmd) h1
    exact sent (TreeColors.Desk.Cmd.seq x0b x1b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Desk.Cmd) h0
    exact sent (TreeColors.Desk.Cmd.call x0b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Desk.Cmd) h0
    exact sent (TreeColors.Desk.Cmd.loop x0b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Desk.Cmd, has w (send val) := by
  rintro w ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ val
  induction val with
  | reset => exact p0
  | ask => exact p1
  | inc => exact p2
  | dec => exact p3
  | dup => exact p4
  | del => exact p5
  | swap => exact p6
  | sub => exact p7
  | seq x0 x1 ih0 ih1 => exact p8 _ _ ih0 ih1
  | call x0 ih0 => exact p9 _ ih0
  | loop x0 ih0 => exact p10 _ ih0

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h2 := Trace.zero (fun s : Signal => s)
    let h19 := h1.relay
    let h20 := Trace.input (fun s : Signal => s)
    let h21 := h19.relay
    let h22 := h20.relay
    let h23 := Trace.input (extend (fun s : Signal => s))
    let h26 := h22.pair (h23.pair (Trace.zero (extend (extend (fun s : Signal => s)))))
    let h30 := (h21.inside h23).ifThen (h21.inside ((Trace.digit 8 (extend (extend (fun s : Signal => s)))).pair h26))
    let h36 := h20.pair (Trace.zero (extend (fun s : Signal => s)))
    let h39 := h19.inside h20
    let h41 := (h39.ifThen (h19.inside ((Trace.digit 9 (extend (fun s : Signal => s))).pair h36))).forallWire
    let h45 := (h39.ifThen (h19.inside ((Trace.digit 10 (extend (fun s : Signal => s))).pair h36))).forallWire
    let h47 := ((((h21.inside h22).ifThen h30).forallWire).forallWire).both (h41.both h45)
    let h48 := (h1.inside ((Trace.digit 7 (fun s : Signal => s)).pair h2)).both h47
    let h49 := (h1.inside ((Trace.digit 6 (fun s : Signal => s)).pair h2)).both h48
    let h50 := (h1.inside ((Trace.digit 5 (fun s : Signal => s)).pair h2)).both h49
    let h51 := (h1.inside ((Trace.digit 4 (fun s : Signal => s)).pair h2)).both h50
    let h52 := (h1.inside ((Trace.digit 3 (fun s : Signal => s)).pair h2)).both h51
    let h53 := (h1.inside ((Trace.digit 2 (fun s : Signal => s)).pair h2)).both h52
    let h54 := (h1.inside ((Trace.digit 1 (fun s : Signal => s)).pair h2)).both h53
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair h2)).both h54)
  decide
end Paint_Desk_Cmd

theorem Area.sim_Desk_Cmd : Area TreeColors.Desk.Cmd 20000 :=
  Area.closure Paint_Desk_Cmd.correct Paint_Desk_Cmd.covered Paint_Desk_Cmd.check

theorem Built.sim_Desk_Cmd_reset : Built TreeColors.Desk.Cmd.reset 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_ask : Built TreeColors.Desk.Cmd.ask 10000000 := by
  apply Built.grow
  · exact (Trace.digit 1 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_inc : Built TreeColors.Desk.Cmd.inc 10000000 := by
  apply Built.grow
  · exact (Trace.digit 2 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_dec : Built TreeColors.Desk.Cmd.dec 10000000 := by
  apply Built.grow
  · exact (Trace.digit 3 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_dup : Built TreeColors.Desk.Cmd.dup 10000000 := by
  apply Built.grow
  · exact (Trace.digit 4 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_del : Built TreeColors.Desk.Cmd.del 10000000 := by
  apply Built.grow
  · exact (Trace.digit 5 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_swap : Built TreeColors.Desk.Cmd.swap 10000000 := by
  apply Built.grow
  · exact (Trace.digit 6 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_sub : Built TreeColors.Desk.Cmd.sub 10000000 := by
  apply Built.grow
  · exact (Trace.digit 7 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_seq : Built TreeColors.Desk.Cmd.seq 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Desk_Cmd
    apply Routed.abs Area.sim_Desk_Cmd
    exact (Trace.digit 8 _).pair (((Routed.var _ TreeColors.Desk.Cmd).wk TreeColors.Desk.Cmd).trace.pair ((Routed.var _ TreeColors.Desk.Cmd).trace.pair (Trace.zero _)))
  decide

theorem Built.sim_Desk_Cmd_call : Built TreeColors.Desk.Cmd.call 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Desk_Cmd
    exact (Trace.digit 9 _).pair ((Routed.var _ TreeColors.Desk.Cmd).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Desk_Cmd_loop : Built TreeColors.Desk.Cmd.loop 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Desk_Cmd
    exact (Trace.digit 10 _).pair ((Routed.var _ TreeColors.Desk.Cmd).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Desk_depth : Built (@TreeColors.Desk.depth) (1000000000) := by
  apply Built.grow
  · let h3 := (Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr (Area.nat.localize (fun _ : Unit => digit 0))
    let h5 := Area.sim_Desk_Cmd.localize h3.plus
    let h6 := h5.here
    let h7 := Area.sim_Desk_Cmd.localize h5.plus
    let h8 := h7.here
    let h9 := (h3.here).down h5
    let h10 := h9.down h7
    let h12 := h6.down h7
    let h21 := ((Built.max.localize h7.plus).call (h10.call h12)).call (h10.call h8)
    let h24 := ((Built.add.localize h7.plus).call h21).call (Live.nat 1 h7.plus)
    let h27 := h5.every (h7.every ((h10.call (((Built.sim_Desk_Cmd_seq.localize h7.plus).call h12).call h8)).is h24))
    let h32 := h9.call h6
    let h34 := Live.nat 1 h5.plus
    let h35 := ((Built.add.localize h5.plus).call h32).call h34
    let h43 := Area.sim_Desk_Cmd.localize h7.plus
    let h50 := (h12.down h43).is (((Built.sim_Desk_Cmd_seq.localize h43.plus).call (h8.down h43)).call (h43.here))
    let h58 := Live.no h7.plus
    let h67 := (h7.every ((h12.is ((Built.sim_Desk_Cmd_loop.localize h7.plus).call h8)).imp h58)).imp (h32.is h34)
    let h68 := (h7.every ((h12.is ((Built.sim_Desk_Cmd_call.localize h7.plus).call h8)).imp h58)).imp h67
    let h70 := h5.every ((h7.every (h43.every (h50.imp (Live.no h43.plus)))).imp h68)
    let h71 := (h5.every ((h9.call ((Built.sim_Desk_Cmd_loop.localize h5.plus).call h6)).is h35)).and h70
    let h73 := h27.and ((h5.every ((h9.call ((Built.sim_Desk_Cmd_call.localize h5.plus).call h6)).is h35)).and h71)
    refine Live.close (Live.solve (h3.lam h73) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨s,a,b,q⟩
      funext t
      induction t with
      | seq x y h k => rw [TreeColors.Desk.depth,s,h,k]
      | call x h => rw [TreeColors.Desk.depth,a,h]
      | loop x h => rw [TreeColors.Desk.depth,b,h]
      | reset | ask | inc | dec | dup | del | swap | sub => symm;apply q <;> intros <;> contradiction
    rintro rfl
    exact ⟨@TreeColors.Desk.depth.eq_1,@TreeColors.Desk.depth.eq_2,
      @TreeColors.Desk.depth.eq_3,@TreeColors.Desk.depth.eq_4⟩
  decide

theorem Built.sim_Desk_Run : Built (@TreeColors.Desk.Run) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := (Area.nat.localize h2.plus).list
    let h7 := Area.prop.localize h2.plus
    let h10 := (Area.sim_Desk_Cmd.localize h2.plus).arr (h6.arr (h6.arr h7))
    let h11 := h10.arr h7
    let h13 := Area.sim_Desk_Cmd.localize h11.plus
    let h16 := (Area.nat.localize h13.plus).list
    let h19 := (Area.nat.localize h16.plus).list
    let h23 := (Area.nat.localize h19.plus).list
    let h27 := (Area.sim_Desk_Cmd.localize h19.plus).arr (h23.arr (h23.arr (Area.prop.localize h19.plus)))
    let h28 := h27.here
    let h41 := (h19.here).down h27
    let h42 := ((h28.call ((((h13.here).down h16).down h19).down h27)).call (((h16.here).down h19).down h27)).call h41
    let h45 := h19.lam (h27.every (((((((h11.here).down h13).down h16).down h19).down h27).call h28).imp h42))
    let h49 := h10.here
    let h50 := Area.nat.localize h10.plus
    let h51 := h50.list
    let h57 := Area.nat.localize h51.plus
    let h62 := ((Live.cons h57).call (Live.nat 0 h51.plus)).call (Live.nil h57)
    let h63 := (((h49.down h51).call (Built.sim_Desk_Cmd_reset.localize h51.plus)).call (h51.here)).call h62
    let h65 := h50.here
    let h66 := Area.nat.localize h50.plus
    let h67 := h66.list
    let h68 := h67.here
    let h69 := h49.down h50
    let h70 := h69.down h67
    let h74 := Live.cons (Area.nat.localize h67.plus)
    let h75 := h65.down h67
    let h76 := h74.call h75
    let h77 := h76.call h68
    let h84 := (h74.call (((((h2.here).down h10).down h50).down h67).call h75)).call h68
    let h87 := h50.every (h67.every (((h70.call (Built.sim_Desk_Cmd_ask.localize h67.plus)).call h77).call h84))
    let h93 := Live.nat 1 h67.plus
    let h96 := (h74.call (((Built.add.localize h67.plus).call h75).call h93)).call h68
    let h99 := h50.every (h67.every (((h70.call (Built.sim_Desk_Cmd_inc.localize h67.plus)).call h77).call h96))
    let h107 := (h74.call (((Built.sub.localize h67.plus).call h75).call h93)).call h68
    let h110 := h50.every (h67.every (((h70.call (Built.sim_Desk_Cmd_dec.localize h67.plus)).call h77).call h107))
    let h116 := h67.every (((h70.call (Built.sim_Desk_Cmd_dup.localize h67.plus)).call h77).call (h76.call h77))
    let h123 := h50.every (h67.every (((h70.call (Built.sim_Desk_Cmd_del.localize h67.plus)).call h77).call h68))
    let h126 := (Area.nat.localize h66.plus).list
    let h127 := h126.here
    let h129 := (h69.down h66).down h126
    let h133 := Live.cons (Area.nat.localize h126.plus)
    let h135 := (h65.down h66).down h126
    let h136 := h133.call h135
    let h137 := (h66.here).down h126
    let h138 := h133.call h137
    let h140 := h136.call (h138.call h127)
    let h144 := ((h129.call (Built.sim_Desk_Cmd_swap.localize h126.plus)).call h140).call (h138.call (h136.call h127))
    let h155 := (h133.call (((Built.sub.localize h126.plus).call h137).call h135)).call h127
    let h158 := h66.every (h126.every (((h129.call (Built.sim_Desk_Cmd_sub.localize h126.plus)).call h140).call h155))
    let h160 := Area.sim_Desk_Cmd.localize h10.plus
    let h161 := h160.here
    let h162 := Area.sim_Desk_Cmd.localize h160.plus
    let h165 := (Area.nat.localize h162.plus).list
    let h168 := (Area.nat.localize h165.plus).list
    let h171 := (Area.nat.localize h168.plus).list
    let h172 := h171.here
    let h173 := h49.down h160
    let h177 := (((h173.down h162).down h165).down h168).down h171
    let h181 := (((h161.down h162).down h165).down h168).down h171
    let h184 := ((h165.here).down h168).down h171
    let h186 := (h168.here).down h171
    let h190 := (((h162.here).down h165).down h168).down h171
    let h199 := ((h177.call (((Built.sim_Desk_Cmd_seq.localize h171.plus).call h181).call h190)).call h184).call h172
    let h201 := (((h177.call h181).call h184).call h186).imp ((((h177.call h190).call h186).call h172).imp h199)
    let h207 := Area.nat.localize h160.plus
    let h208 := h207.here
    let h209 := Area.nat.localize h207.plus
    let h212 := (Area.nat.localize h209.plus).list
    let h213 := h212.here
    let h214 := h173.down h207
    let h216 := (h214.down h209).down h212
    let h217 := h161.down h207
    let h219 := (h217.down h209).down h212
    let h221 := Area.nat.localize h212.plus
    let h222 := Live.cons h221
    let h225 := h222.call ((h208.down h209).down h212)
    let h226 := Live.nil h221
    let h230 := h222.call ((h209.here).down h212)
    let h238 := h230.call h213
    let h239 := ((h216.call ((Built.sim_Desk_Cmd_call.localize h212.plus).call h219)).call (h225.call h213)).call h238
    let h242 := h209.every (h212.every ((((h216.call h219).call (h225.call h226)).call (h230.call h226)).imp h239))
    let h245 := h207.list
    let h256 := ((Live.cons (Area.nat.localize h245.plus)).call (Live.nat 0 h245.plus)).call (h245.here)
    let h257 := ((h173.down h245).call ((Built.sim_Desk_Cmd_loop.localize h245.plus).call (h161.down h245))).call h256
    let h261 := h209.list
    let h264 := (Area.nat.localize h261.plus).list
    let h267 := (Area.nat.localize h264.plus).list
    let h268 := h267.here
    let h271 := ((h214.down h261).down h264).down h267
    let h274 := ((h217.down h261).down h264).down h267
    let h283 := Live.nat 1 h267.plus
    let h284 := ((Built.add.localize h267.plus).call (((h208.down h261).down h264).down h267)).call h283
    let h288 := ((Live.cons (Area.nat.localize h267.plus)).call h284).call (((h261.here).down h264).down h267)
    let h290 := (h264.here).down h267
    let h294 := h271.call ((Built.sim_Desk_Cmd_loop.localize h267.plus).call h274)
    let h299 := ((h294.call h290).call h268).imp ((h294.call h288).call h268)
    let h304 := h207.every (h261.every (h264.every (h267.every ((((h271.call h274).call h288).call h290).imp h299))))
    let h307 := (h160.every (h207.every h242)).and ((h160.every (h245.every (h257.call h256))).and (h160.every h304))
    let h309 := (h50.every h158).and ((h160.every (h162.every (h165.every (h168.every (h171.every h201))))).and h307)
    let h313 := h110.and ((h50.every h116).and (h123.and ((h50.every (h66.every (h126.every h144))).and h309)))
    let h318 := (h11.lam (h13.lam (h16.lam h45))).call (h10.lam ((h51.every h63).and (h87.and (h99.and h313))))
    refine Live.close (Live.congr (h2.lam h318) ?_)
    intro _
    funext b0 b1 b2 b3
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Desk.Run b0) ⟨(@TreeColors.Desk.Run.reset b0), (@TreeColors.Desk.Run.ask b0),
        (@TreeColors.Desk.Run.inc b0), (@TreeColors.Desk.Run.dec b0), (@TreeColors.Desk.Run.dup b0),
        (@TreeColors.Desk.Run.del b0), (@TreeColors.Desk.Run.swap b0), (@TreeColors.Desk.Run.sub b0),
        (@TreeColors.Desk.Run.seq b0), (@TreeColors.Desk.Run.call b0), (@TreeColors.Desk.Run.done b0),
        (@TreeColors.Desk.Run.more b0)⟩
    intro m r
    rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
    induction m with
    | @reset x0 => exact h0 x0
    | @ask x0 x1 => exact h1 x0 x1
    | @inc x0 x1 => exact h2 x0 x1
    | @dec x0 x1 => exact h3 x0 x1
    | @dup x0 x1 => exact h4 x0 x1
    | @del x0 x1 => exact h5 x0 x1
    | @swap x0 x1 x2 => exact h6 x0 x1 x2
    | @sub x0 x1 x2 => exact h7 x0 x1 x2
    | @seq x0 x1 x2 x3 x4 _x5 _x6 ih0 ih1 => exact h8 x0 x1 x2 x3 x4 ih0 ih1
    | @call x0 x1 x2 x3 _x4 ih0 => exact h9 x0 x1 x2 x3 ih0
    | @done x0 x1 => exact h10 x0 x1
    | @more x0 x1 x2 x3 x4 _x5 _x6 ih0 ih1 => exact h11 x0 x1 x2 x3 x4 ih0 ih1
  decide

theorem Built.sim_Desk_Solves : Built (@TreeColors.Desk.Solves) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.sim_Desk_Cmd.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Run.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h18 := Area.nat.localize h8.plus
    let h19 := Live.cons h18
    let h22 := Live.nil h18
    let h28 := h8.lam ((h17.call ((h19.call ((h6.here).down h8)).call h22)).call ((h19.call (h8.here)).call h22))
    exact Live.close (h2.lam (h4.lam (h6.lam h28)))
  decide

theorem Built.sim_Desk_Spectrum : Built (@TreeColors.Desk.Spectrum) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Desk_Cmd.localize h6.plus
    let h9 := h8.here
    let h18 := ((h4.here).down h6).down h8
    let h19 := ((Built.mul.localize h8.plus).call (Live.nat 2 h8.plus)).call h18
    let h20 := ((Built.upto.localize h8.plus).call ((Built.sim_Desk_depth.localize h8.plus).call h9)).call h19
    let h26 := ((Built.sim_Desk_Solves.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h9
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.any (h20.and ((h26.call h18).call ((h6.here).down h8)))))))
  decide

theorem Built.sim_Trials_answers : Built (@TreeColors.Trials.answers) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h17 := (Built.sim_Desk_Run.localize h10.plus).call (((((h2.here).down h4).down h6).down h8).down h10)
    let h21 := Area.nat.localize h10.plus
    let h22 := Live.cons h21
    let h29 := Live.nil h21
    let h31 := (h22.call ((((h4.here).down h6).down h8).down h10)).call ((h22.call ((h8.here).down h10)).call h29)
    let h39 := ((Built.less.localize h10.plus).call (Live.nat 0 h10.plus)).call h11
    let h41 := h10.any ((((h17.call (((h6.here).down h8).down h10)).call h31).call ((h22.call h11).call h29)).and h39)
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.lam h41))))
  decide

theorem Built.sim_Trials_testable : Built (@TreeColors.Trials.testable) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h7 := h6.here
    let h15 := (h4.here).down h6
    let h16 := ((Built.mul.localize h6.plus).call (Live.nat 2 h6.plus)).call h15
    let h17 := ((Built.upto.localize h6.plus).call ((Built.sim_Desk_depth.localize h6.plus).call h7)).call h16
    let h18 := Area.nat.localize h6.plus
    let h20 := Area.nat.localize h18.plus
    let h27 := (Built.sim_Desk_Run.localize h20.plus).call (((((h2.here).down h4).down h6).down h18).down h20)
    let h31 := Area.nat.localize h20.plus
    let h32 := Live.cons h31
    let h38 := Live.nil h31
    let h40 := (h32.call ((h15.down h18).down h20)).call ((h32.call ((h18.here).down h20)).call h38)
    let h45 := h20.any (((h27.call ((h7.down h18).down h20)).call h40).call ((h32.call (h20.here)).call h38))
    exact Live.close (h2.lam (h4.lam (h6.lam (h17.and (h18.every h45)))))
  decide

theorem Built.sim_Trials_enough : Built (@TreeColors.Trials.enough) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Desk_Cmd.localize h6.plus
    let h10 := Area.sim_Desk_Cmd.localize h8.plus
    let h11 := h10.here
    let h16 := ((((h2.here).down h4).down h6).down h8).down h10
    let h20 := (((h4.here).down h6).down h8).down h10
    let h21 := ((Built.sim_Trials_testable.localize h10.plus).call h16).call h20
    let h22 := (h8.here).down h10
    let h25 := Area.nat.localize h10.plus
    let h26 := h25.here
    let h37 := ((Built.sim_Trials_answers.localize h25.plus).call (h16.down h25)).call (h20.down h25)
    let h44 := ((h37.call (h22.down h25)).call h26).iff ((h37.call (h11.down h25)).call h26)
    let h45 := (((Built.less.localize h25.plus).call h26).call ((((h6.here).down h8).down h10).down h25)).imp h44
    let h52 := h8.every (h10.every ((h21.call h22).imp ((h21.call h11).imp ((h25.every h45).imp (h25.every h44)))))
    exact Live.close (h2.lam (h4.lam (h6.lam h52)))
  decide

theorem Built.sim_Trials_length : Built (@TreeColors.Trials.length) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Trials_enough.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Trials_run : Built (@TreeColors.Trials.run) (1000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_CircuitTowers_moves.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Trials_length.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Clocks_asks : Built (@TreeColors.Clocks.asks) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h16 := (h4.here).down h6
    let h18 := (((Built.sim_Desk_Spectrum.localize h6.plus).call (((h2.here).down h4).down h6)).call h16).call h7
    let h22 := h2.lam (h4.lam (h6.lam ((((Built.less.localize h6.plus).call (Live.nat 0 h6.plus)).call h7).and h18)))
    exact Live.close h22
  decide

theorem Built.sim_Clocks_displays : Built (@TreeColors.Clocks.displays) (1000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h30 := ((Built.mod.localize h11.plus).call h12).call ((((h4.here).down h6).down h9).down h11)
    let h31 := (((h9.here).down h11).call ((((((h2.here).down h4).down h6).down h9).down h11).call h12)).is h30
    let h33 := h11.every ((((Built.upto.localize h11.plus).call (((h6.here).down h9).down h11)).call h12).imp h31)
    exact Live.close (h2.lam (h4.lam (h6.any (h9.any h33))))
  decide

theorem Built.sim_Clocks_serves : Built (@TreeColors.Clocks.serves) (10000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h14 := (h9.here).down h11
    let h20 := h11.every (((Built.less.localize h11.plus).call (h14.call h12)).call (((h6.here).down h9).down h11))
    let h21 := Area.nat.localize h11.plus
    let h22 := h21.here
    let h23 := h14.down h21
    let h24 := h12.down h21
    let h28 := Built.add.localize h21.plus
    let h30 := Live.nat 1 h21.plus
    let h36 := (h23.call ((h28.call h24).call h30)).is (h23.call ((h28.call h22).call h30))
    let h45 := (Built.sim_Clocks_asks.localize h11.plus).call (((((h2.here).down h4).down h6).down h9).down h11)
    let h53 := ((Built.sim_Clocks_displays.localize h11.plus).call h14).call h12
    let h55 := h11.every (((h45.call ((((h4.here).down h6).down h9).down h11)).call h12).imp h53)
    let h58 := h9.lam (h20.and ((h11.every (h21.every (((h23.call h24).is (h23.call h22)).imp h36))).and h55))
    exact Live.close (h2.lam (h4.lam (h6.lam h58)))
  decide

theorem Built.sim_Clocks_price : Built (@TreeColors.Clocks.price) (100000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h7 := Area.nat.localize h4.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h18 := ((h4.here).down h7).down h10
    let h19 := ((Built.sim_Clocks_serves.localize h10.plus).call ((((h2.here).down h4).down h7).down h10)).call h18
    let h25 := (Built.mini.localize h4.plus).call (h7.lam (h10.any ((h19.call ((h7.here).down h10)).call (h10.here))))
    exact Live.close (h2.lam (h4.lam h25))
  decide

theorem Built.sim_Clocks_run : Built (@TreeColors.Clocks.run) (1000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Trials_run.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Clocks_price.localize (fun _ : Unit => digit 0)).call h2)
  decide
end
end Kinetic

/- KineticTraffic -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Breakup_balance : Built (@TreeColors.Breakup.balance) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h7 := Area.nat.localize h4.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h17 := ((h4.here).down h7).down h9
    let h18 := ((Built.sim_Desk_Spectrum.localize h9.plus).call ((((h2.here).down h4).down h7).down h9)).call h17
    let h21 := (h7.here).down h9
    let h24 := Built.mod.localize h9.plus
    let h26 := Live.nat 2 h9.plus
    let h30 := ((h24.call h21).call h26).is ((h24.call h10).call h26)
    let h34 := (h9.any ((h18.call h10).and ((((Built.upto.localize h9.plus).call h21).call h10).and h30))).neg
    refine Live.close (Live.congr (h2.lam (h4.lam ((Built.mini.localize h4.plus).call (h7.lam h34)))) ?_)
    intro _
    funext f n
    rw [TreeColors.Breakup.exactBalance]
    apply congrArg TreeColors.minimum
    funext h
    exact propext (not_congr (TreeColors.Breakup.split f n h).symm)
  decide

theorem Built.sim_Breakup_run : Built (@TreeColors.Breakup.run) (100000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h3 := Area.nat.localize h1.plus
    let h9 := Built.sim_Clocks_run.localize h1.plus
    let h10 := (((Live.sim_repeatOp (h3.arr h3)).call (Built.sim_Breakup_balance.localize h1.plus)).call h2).call h9
    exact Live.close (h1.lam (h10.call h2))
  decide

theorem Built.sim_Desk_pool : Built (@TreeColors.Desk.pool) (100000000000000) := by
  apply Built.grow
  · let h3 := (Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).list
    let h4 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h3
    let h5 := h4.here
    let h11 := Area.nat.localize h4.plus
    let h12 := h11.here
    let h13 := h5.down h11
    let h16 := Area.sim_Desk_Cmd.localize h11.plus
    let h17 := Live.append h16
    let h18 := Live.cons h16
    let h36 := (h18.call (Built.sim_Desk_Cmd_sub.localize h11.plus)).call (Live.nil h16)
    let h37 := (h18.call (Built.sim_Desk_Cmd_swap.localize h11.plus)).call h36
    let h38 := (h18.call (Built.sim_Desk_Cmd_del.localize h11.plus)).call h37
    let h39 := (h18.call (Built.sim_Desk_Cmd_dup.localize h11.plus)).call h38
    let h40 := (h18.call (Built.sim_Desk_Cmd_dec.localize h11.plus)).call h39
    let h41 := (h18.call (Built.sim_Desk_Cmd_inc.localize h11.plus)).call h40
    let h42 := (h18.call (Built.sim_Desk_Cmd_ask.localize h11.plus)).call h41
    let h45 := Live.map h16 h16
    let h48 := h13.call h12
    let h53 := (h45.call (Built.sim_Desk_Cmd_loop.localize h11.plus)).call h48
    let h54 := (h17.call ((h45.call (Built.sim_Desk_Cmd_call.localize h11.plus)).call h48)).call h53
    let h56 := h17.call ((h17.call ((h18.call (Built.sim_Desk_Cmd_reset.localize h11.plus)).call h42)).call h54)
    let h59 := Area.sim_Desk_Cmd.localize h16.plus
    let h66 := (h13.down h16).call (h12.down h16)
    let h67 := ((Live.map h59 h59).call ((Built.sim_Desk_Cmd_seq.localize h16.plus).call (h16.here))).call h66
    let h73 := h11.every ((h13.call (h12.succ)).is (h56.call (((Live.flatMap h16 h16).call (h16.lam h67)).call h48)))
    refine Live.close (Live.solve (h4.lam (((h5.call (Live.nat 0 h4.plus)).is (Live.nil (Area.sim_Desk_Cmd.localize h4.plus))).and h73)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Desk.pool.eq_1,t0]
      | succ m ih => rw [TreeColors.Desk.pool.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Desk.pool.eq_1,@TreeColors.Desk.pool.eq_2⟩
  decide

theorem Live.sim_Ports_once {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Ports.once (A i)) (10000000*u0 + 10000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h2 := h1.arr h1
    let h3 := h2.here
    let h4 := zA.down h2
    let h5 := Live.nil h4
    let h9 := h4.down h4
    let h10 := h9.list
    let h11 := h10.here
    let h13 := (h3.down h4).down h10
    let h14 := h9.down h10
    let h16 := (h4.here).down h10
    let h17 := (Live.cons h14).call h16
    let h23 := h13.call h11
    let h27 := h10.every ((h13.call (h17.call h11)).is ((((Live.mem h14).call h11).call h16).ite h23 (h17.call h23)))
    refine Live.solve (h2.lam (((h3.call h5).is h5).and (h4.every h27))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      induction l with
      | nil => exact b.symm
      | cons x l ih =>
        rw [TreeColors.Ports.once,t,ih]
        by_cases w : x ∈ l <;> simp [containsItem,w]
    rintro rfl
    refine ⟨rfl,fun x l => ?_⟩
    rw [TreeColors.Ports.once]
    by_cases w : x ∈ l <;> simp [containsItem,w]
  omega

theorem Live.sim_Ports_valid {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) {B : ι → Type} [∀ i, Code (B i)] {u1 : Nat} (zB : Zone e B u1) :
    Live e (fun i => @TreeColors.Ports.valid (A i) (B i)) (10000000*u0 + 10000000*u1 + 10000000) := by
  apply Live.bump
  · let h1 := zA.arr zB
    let h3 := zA.down h1
    let h5 := h3.arr (zB.down h1)
    let h7 := h3.down h5
    let h8 := h7.list
    let h10 := Area.nat.localize h8.plus
    let h13 := (h7.down h8).down h10
    let h15 := h13.arr (Area.nat.localize h10.plus)
    let h17 := h13.down h15
    let h18 := h17.here
    let h19 := h17.down h17
    let h23 := (((h8.here).down h10).down h15).down h17
    let h25 := ((Live.mem h19).call h23).call h18
    let h27 := (h15.here).down h17
    let h33 := h25.imp (((Built.less.localize h17.plus).call (h27.call h18)).call (((h10.here).down h15).down h17))
    let h35 := h19.here
    let h41 := h27.down h19
    let h42 := h18.down h19
    let h51 := ((((((h1.here).down h5).down h8).down h10).down h15).down h17).down h19
    let h59 := (((((h5.here).down h8).down h10).down h15).down h17).down h19
    let h65 := (((h51.call h42).is (h51.call h35)).or ((h59.call h42).is (h59.call h35))).imp (h42.is h35)
    let h66 := ((h41.call h42).is (h41.call h35)).imp h65
    let h70 := h17.every (h25.imp (h19.every ((((Live.mem (h19.down h19)).call (h23.down h19)).call h35).imp h66)))
    exact (h1.lam (h5.lam (h8.lam (h10.lam (h15.lam ((h17.every h33).and h70))))))
  omega

theorem Built.sim_Ports_leftPort : Built (@TreeColors.Ports.leftPort) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h4 := h1.prod (h1.prod (Area.nat.localize (fun _ : Unit => digit 0)))
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    exact Live.close (h4.lam ((Live.fst h6 (h6.prod (Area.nat.localize h4.plus))).call (h4.here)))
  decide

theorem Built.sim_Ports_rightPort : Built (@TreeColors.Ports.rightPort) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h4 := h1.prod (h1.prod (Area.nat.localize (fun _ : Unit => digit 0)))
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h7 := Area.nat.localize h4.plus
    exact Live.close (h4.lam ((Live.fst h6 h7).call ((Live.snd h6 (h6.prod h7)).call (h4.here))))
  decide

theorem Built.sim_Ports_load : Built (@TreeColors.Ports.load) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h8 := Area.sim_Desk_Cmd.localize h6.plus
    let h19 := ((Built.sim_Desk_Cmd_seq.localize h8.plus).call ((h6.here).down h8)).call (h8.here)
    let h20 := ((Built.sim_Desk_Solves.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h19
    let h27 := h4.lam (h6.lam (h8.lam ((Built.mini.localize h8.plus).call (h20.call (((h4.here).down h6).down h8)))))
    exact Live.close (h2.lam h27)
  decide

theorem Built.sim_Ports_traffic : Built (@TreeColors.Ports.traffic) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h9 := h6.prod (h6.prod (Area.nat.localize h4.plus))
    let h13 := Area.sim_Desk_Cmd.localize h6.plus
    let h18 := h13.here
    let h19 := Area.nat.localize h13.plus
    let h20 := Area.sim_Desk_Cmd.localize h13.plus
    let h25 := Area.sim_Desk_Cmd.localize h19.plus
    let h26 := Area.nat.localize h19.plus
    let h29 := (h6.here).down h13
    let h35 := ((Live.paired h25 h26).call (h18.down h19)).call (h19.here)
    let h37 := h19.lam (((Live.paired h25 (h25.prod h26)).call (h29.down h19)).call h35)
    let h45 := h5.down h6
    let h46 := h45.down h13
    let h47 := ((Built.sim_Ports_load.localize h13.plus).call ((((h2.here).down h4).down h6).down h13)).call h46
    let h50 := (Built.range.localize h13.plus).call ((h47.call h29).call h18)
    let h52 := h13.lam (((Live.map h19 (h20.prod (h20.prod h19))).call h37).call h50)
    let h55 := (Built.sim_Desk_pool.localize h6.plus).call h45
    let h57 := h6.lam (((Live.flatMap h13 (h13.prod (h13.prod (Area.nat.localize h6.plus)))).call h52).call h55)
    let h61 := ((Live.flatMap h6 h9).call h57).call ((Built.sim_Desk_pool.localize h4.plus).call h5)
    exact Live.close (h2.lam (h4.lam ((Live.sim_Ports_once h9).call h61)))
  decide

theorem Built.sim_Ports_cost : Built (@TreeColors.Ports.cost) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h5 := (h1.prod (h1.prod (Area.nat.localize (fun _ : Unit => digit 0)))).list
    let h8 := Area.nat.localize h5.plus
    let h10 := Area.sim_Desk_Cmd.localize h8.plus
    let h11 := Area.nat.localize h8.plus
    let h14 := (h10.prod (h10.prod h11)).arr h11
    let h16 := Area.sim_Desk_Cmd.localize h14.plus
    let h21 := Built.sim_Ports_leftPort.localize h14.plus
    let h23 := Built.sim_Ports_rightPort.localize h14.plus
    let h24 := ((Live.sim_Ports_valid (h16.prod (h16.prod (Area.nat.localize h14.plus))) h16).call h21).call h23
    let h31 := h14.any (((h24.call (((h5.here).down h8).down h14)).call ((h8.here).down h14)).call (h14.here))
    exact Live.close (h5.lam ((Built.mini.localize h5.plus).call (h8.lam h31)))
  decide

theorem Built.sim_Ports_switchTime : Built (@TreeColors.Ports.switchTime) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Ports_traffic.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.sim_Ports_cost.localize h4.plus).call h10)))
  decide

theorem Built.sim_Levels_corridor : Built (@TreeColors.Levels.corridor) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h10 := Area.nat.localize h8.plus
    let h17 := (h6.here).down h8
    let h21 := ((Built.add.localize h8.plus).call (h17.call h9)).call (Live.nat 1 h8.plus)
    let h24 := ((((Live.sim_repeatOp (h10.arr h10)).call (((h3.here).down h6).down h8)).call h21).call h17).call h9
    exact Live.close (h3.lam (h6.lam (h8.lam h24)))
  decide

theorem Built.sim_Ports_run : Built (@TreeColors.Ports.run) (10000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Ports_switchTime.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Breakup_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_corridor.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide
end
end Kinetic

/- KineticEnclosures -/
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
end
end Kinetic

/- KineticTransport -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Paint_Levels_Plan

def encode : TreeColors.Levels.Plan → Signal
  | .bud => pair (digit 0) (digit 0)
  | .fan x0 => pair (digit 1) (pair (graph (fun i => encode (x0 i))) (digit 0))

theorem unstamp {lft rgt : TreeColors.Levels.Plan} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | bud =>
    cases rgt with
    | bud =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | fan x0 ih0 =>
    cases rgt with
    | fan x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := funext fun n => ih0 n (graphInj (pairEq.mp q).1 n)
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Levels.Plan := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (∀ x0, layerIn w x0 → has w (pair (digit 1) (pair x0 (digit 0))))

theorem correct : stable (field TreeColors.Levels.Plan) := by
  refine ⟨?_,?_⟩
  · exact sent TreeColors.Levels.Plan.bud
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := unmap (α:=TreeColors.Levels.Plan) h0
    exact sent (TreeColors.Levels.Plan.fan x0b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Levels.Plan, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | bud => exact p0
  | fan x0 ih0 => exact p1 _ (mappedIn x0 w ih0)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h5 := h1.relay
    let h6 := Trace.input (fun s : Signal => s)
    let h8 := h6.pair (Trace.zero (extend (fun s : Signal => s)))
    let h13 := ((h5.layer h6).ifThen (h5.inside ((Trace.digit 1 (extend (fun s : Signal => s))).pair h8))).forallWire
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair (Trace.zero (fun s : Signal => s)))).both h13)
  decide
end Paint_Levels_Plan

theorem Area.sim_Levels_Plan : Area TreeColors.Levels.Plan 20000 :=
  Area.closure Paint_Levels_Plan.correct Paint_Levels_Plan.covered Paint_Levels_Plan.check

theorem Built.sim_Levels_Plan_bud : Built TreeColors.Levels.Plan.bud 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Levels_Plan_fan : Built TreeColors.Levels.Plan.fan 10000000 := by
  apply Built.grow
  · apply Routed.abs (Area.nat.arr Area.sim_Levels_Plan)
    exact (Trace.digit 1 _).pair ((Routed.var _ (Nat → TreeColors.Levels.Plan)).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Freight_demands : Built (@TreeColors.Freight.demands) (10000000000000) := by
  apply Built.grow
  · let h2 := (Area.int.localize (fun _ : Unit => digit 0)).list
    let h3 := h2.arr h2
    let h4 := h3.here
    let h5 := Area.int.localize h3.plus
    let h6 := Live.nil h5
    let h9 := h5.here
    let h10 := h4.down h5
    let h11 := Area.int.localize h5.plus
    let h12 := Live.cons h11
    let h14 := Live.nil h11
    let h21 := (h12.call ((Built.sim_Int_ofNat.localize h5.plus).call (Live.nat 0 h5.plus))).call h14
    let h26 := (Area.int.localize h11.plus).list
    let h29 := (h10.down h11).down h26
    let h31 := Live.cons (Area.int.localize h26.plus)
    let h33 := (h9.down h11).down h26
    let h35 := (h11.here).down h26
    let h37 := (h31.call h35).call (h26.here)
    let h45 := (h31.call (((Built.int_sub.localize h26.plus).call h33).call h35)).call (h29.call h37)
    let h49 := h5.every (h11.every (h26.every ((h29.call ((h31.call h33).call h37)).is h45)))
    refine Live.close (Live.solve (h3.lam (((h4.call h6).is h6).and ((h5.every ((h10.call ((h12.call h9).call h14)).is h21)).and h49))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b,c⟩
      funext l
      induction l with
      | nil => exact a.symm
      | cons x l ih =>
        cases l with
        | nil => exact (b x).symm
        | cons y l => rw [TreeColors.Freight.demands,c,ih]
    rintro rfl
    exact ⟨@TreeColors.Freight.demands.eq_1,@TreeColors.Freight.demands.eq_2,
      @TreeColors.Freight.demands.eq_3⟩
  decide

theorem Built.sim_Freight_cost : Built (@TreeColors.Freight.cost) (10000000000000) := by
  apply Built.grow
  · let h4 := ((Area.int.localize (fun _ : Unit => digit 0)).list).arr (Area.nat.localize (fun _ : Unit => digit 0))
    let h5 := h4.here
    let h6 := Area.int.localize h4.plus
    let h13 := (Area.int.localize h6.plus).list
    let h14 := h13.here
    let h16 := (h5.down h6).down h13
    let h19 := (h6.here).down h13
    let h28 := ((Built.add.localize h13.plus).call ((Built.int_abs.localize h13.plus).call h19)).call (h16.call h14)
    let h31 := h6.every (h13.every ((h16.call (((Live.cons (Area.int.localize h13.plus)).call h19).call h14)).is h28))
    refine Live.close (Live.solve (h4.lam (((h5.call (Live.nil h6)).is (Live.nat 0 h4.plus)).and h31)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      induction l with
      | nil => exact b.symm
      | cons x l ih => rw [TreeColors.Freight.cost,t,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Freight.cost.eq_1,@TreeColors.Freight.cost.eq_2⟩
  decide

theorem Built.sim_Freight_manifest : Built (@TreeColors.Freight.manifest) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h7 := (Area.int.localize h4.plus).list
    let h8 := h7.here
    let h10 := Area.int.localize h7.plus
    let h14 := (h4.here).down h7
    let h16 := h10.here
    let h27 := h14.down h10
    let h28 := ((Built.sim_Desk_Spectrum.localize h10.plus).call ((((h2.here).down h4).down h7).down h10)).call h27
    let h31 := h28.call ((Built.int_abs.localize h10.plus).call h16)
    let h33 := h10.every ((((Live.mem (Area.int.localize h10.plus)).call (h8.down h10)).call h16).imp h31)
    let h36 := h4.lam (h7.lam ((((Built.upto.localize h7.plus).call ((Live.length h10).call h8)).call h14).and h33))
    exact Live.close (h2.lam h36)
  decide

theorem Built.sim_Freight_saved : Built (@TreeColors.Freight.saved) (100000000000000000) := by
  apply Built.grow
  · let h2 := (Area.int.localize (fun _ : Unit => digit 0)).list
    let h4 := Area.nat.localize h2.plus
    let h7 := (Area.int.localize h4.plus).list
    let h8 := h7.here
    let h9 := Built.sim_Freight_demands.localize h7.plus
    let h19 := (h4.here).down h7
    let h20 := ((Built.upto.localize h7.plus).call ((Built.sim_Freight_cost.localize h7.plus).call h8)).call h19
    exact Live.close (h2.lam (h4.lam (h7.any (((h9.call h8).is (h9.call (((h2.here).down h4).down h7))).and h20))))
  decide

theorem Built.sim_Freight_service : Built (@TreeColors.Freight.service) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h9 := (Area.int.localize h6.plus).list
    let h10 := h9.here
    let h17 := ((h4.here).down h6).down h9
    let h18 := ((Built.sim_Freight_manifest.localize h9.plus).call ((((h2.here).down h4).down h6).down h9)).call h17
    let h24 := (h18.call h10).imp (((Built.sim_Freight_saved.localize h9.plus).call h10).call ((h6.here).down h9))
    exact Live.close (h2.lam (h4.lam (h6.lam (h9.every h24))))
  decide

theorem Built.sim_Freight_price : Built (@TreeColors.Freight.price) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Freight_service.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Live.sim_Levels_traverse {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Levels.traverse (A i)) (100000*u0 + 100000) := by
  apply Live.bump
  · let h3 := (Area.nat.localize e).arr (zA.arr zA)
    let h4 := h3.arr h3
    let h7 := zA.down h4
    let h9 := (Area.nat.localize h4.plus).arr (h7.arr h7)
    let h11 := h7.down h9
    let h12 := h11.here
    let h14 := ((h4.here).down h9).down h11
    let h15 := (h9.here).down h11
    let h23 := Area.nat.localize h11.plus
    let h24 := h23.here
    let h26 := h15.down h23
    let h27 := (h14.down h23).call h26
    let h30 := h12.down h23
    let h37 := h23.every (((h27.call (h24.succ)).call h30).is ((h26.call h24).call ((h27.call h24).call h30)))
    let h39 := h9.every (h11.every h37)
    let h41 := h4.lam ((h9.every (h11.every ((((h14.call h15).call (Live.nat 0 h11.plus)).call h12).is h12))).and h39)
    refine Live.solve h41 ?_
    intro i f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m a2
      induction m generalizing a2 with
      | zero => rw [TreeColors.Levels.traverse.eq_1,t0]
      | succ m ih => rw [TreeColors.Levels.traverse.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Levels.traverse.eq_1 (A i),@TreeColors.Levels.traverse.eq_2 (A i)⟩
  omega

theorem Built.sim_Levels_combine : Built (@TreeColors.Levels.combine) (1000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h5 := h4.arr h4
    let h7 := h1.arr (h5.arr h5)
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h12 := h11.arr h11
    let h13 := h12.arr h12
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.arr h15
    let h17 := h16.arr h16
    let h18 := h17.arr h17
    let h21 := Area.nat.localize h18.plus
    let h23 := Area.nat.localize h21.plus
    let h24 := h23.arr h23
    let h25 := h24.arr h24
    let h26 := h25.arr h25
    let h32 := (Live.sim_Levels_traverse (h26.arr h26)).call ((((h7.here).down h13).down h18).down h21)
    let h39 := h21.lam (((h32.call (h21.here)).call (((h13.here).down h18).down h21)).call ((h18.here).down h21))
    exact Live.close (h7.lam (h13.lam (h18.lam ((Built.sim_Levels_along.localize h18.plus).call h39))))
  decide

theorem Built.sim_Levels_Plan_act : Built (@TreeColors.Levels.Plan.act) (10000000000000000000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h5 := h4.arr h4
    let h6 := h5.arr h5
    let h8 := (Area.sim_Levels_Plan.localize (fun _ : Unit => digit 0)).arr (h6.arr h6)
    let h9 := h8.here
    let h13 := (h9.call (Built.sim_Levels_Plan_bud.localize h8.plus)).is (Built.sim_Levels_climb.localize h8.plus)
    let h16 := (Area.nat.localize h8.plus).arr (Area.sim_Levels_Plan.localize h8.plus)
    let h17 := h16.here
    let h18 := h9.down h16
    let h23 := Area.nat.localize h16.plus
    let h29 := h23.lam ((h18.down h23).call ((h17.down h23).call (h23.here)))
    let h30 := (Built.sim_Levels_combine.localize h16.plus).call h29
    let h33 := h13.and (h16.every ((h18.call ((Built.sim_Levels_Plan_fan.localize h16.plus).call h17)).is h30))
    refine Live.close (Live.solve (h8.lam h33) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext p
      induction p with
      | bud => exact a.symm
      | fan g ih => rw [TreeColors.Levels.Plan.act,b];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Levels.Plan.act.eq_1,@TreeColors.Levels.Plan.act.eq_2⟩
  decide

theorem Built.sim_Levels_uniform : Built (@TreeColors.Levels.uniform) (1000000000) := by
  apply Built.grow
  · let h2 := Area.sim_Levels_Plan.localize (fun _ : Unit => digit 0)
    let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h2
    let h4 := h3.here
    let h9 := Area.nat.localize h3.plus
    let h10 := h9.here
    let h11 := h4.down h9
    let h15 := Area.nat.localize h9.plus
    let h16 := h15.here
    let h21 := (Built.sim_Levels_Plan_fan.localize h9.plus).call (h15.lam ((h11.down h15).call (h10.down h15)))
    let h23 := h9.every ((h11.call (h10.succ)).is h21)
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is (Built.sim_Levels_Plan_bud.localize h3.plus)).and h23)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Levels.uniform.eq_1,t0]
      | succ m ih => rw [TreeColors.Levels.uniform.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Levels.uniform.eq_1,@TreeColors.Levels.uniform.eq_2⟩
  decide

theorem Built.sim_Levels_canopy : Built (@TreeColors.Levels.canopy) (100000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_uniform.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_Plan_fan.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_engine84 : Built (@TreeColors.Levels.engine84) (1000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_canopy.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_engine83.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_Plan_act.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_control84 : Built (@TreeColors.Levels.control84) (10000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control83.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine84.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Freight_run : Built (@TreeColors.Freight.run) (10000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Freight_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Pasture_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control84.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide
end
end Kinetic

/- KineticBlueprints -/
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
end
end Kinetic

/- KineticNetwork -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

def cmdIndex (x : TreeColors.Desk.Cmd) (xs : List TreeColors.Desk.Cmd) := xs.idxOf x

theorem Built.cmdIndex : Built (@cmdIndex) (100000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h5 := h1.arr ((h1.list).arr (Area.nat.localize (fun _ : Unit => digit 0)))
    let h7 := Area.sim_Desk_Cmd.localize h5.plus
    let h8 := h7.here
    let h9 := (h5.here).down h7
    let h11 := Area.sim_Desk_Cmd.localize h7.plus
    let h19 := (Area.sim_Desk_Cmd.localize h11.plus).list
    let h20 := h19.here
    let h24 := (h8.down h11).down h19
    let h25 := ((h9.down h11).down h19).call h24
    let h28 := (h11.here).down h19
    let h36 := (h24.is h28).ite (Live.nat 0 h19.plus) ((h25.call h20).succ)
    let h38 := h19.every ((h25.call (((Live.cons (Area.sim_Desk_Cmd.localize h19.plus)).call h28).call h20)).is h36)
    let h41 := (h7.every (((h9.call h8).call (Live.nil h11)).is (Live.nat 0 h7.plus))).and (h7.every (h11.every h38))
    refine Live.close (Live.solve (h5.lam h41) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext x l
      induction l with
      | nil => exact (b x).symm
      | cons y l ih =>
        rw [t,← ih]
        by_cases h : x = y
        · subst y;simp [Kinetic.cmdIndex]
        simp [Kinetic.cmdIndex,List.idxOf_cons,h,Ne.symm h]
    rintro rfl
    refine ⟨fun x => rfl,fun x y l => ?_⟩
    by_cases h : x = y
    · subst y;simp [Kinetic.cmdIndex]
    simp [Kinetic.cmdIndex,List.idxOf_cons,h,Ne.symm h]
  decide

theorem Built.sim_Exchange_code : Built (@TreeColors.Exchange.code) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := (Built.sim_Desk_depth.localize h1.plus).call h2
    let h11 := ((Built.cmdIndex.localize h1.plus).call h2).call ((Built.sim_Desk_pool.localize h1.plus).call h5)
    exact Live.close (h1.lam (((Built.sim_Alphabet_pair.localize h1.plus).call h5).call h11))
  decide

theorem Built.sim_Exchange_address : Built (@TreeColors.Exchange.address) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h12 := (Built.sim_Exchange_code.localize h3.plus).call ((h1.here).down h3)
    let h14 := ((Built.sim_Alphabet_pair.localize h3.plus).call h12).call (h3.here)
    let h16 := (Built.add.localize h3.plus).call (((Built.mul.localize h3.plus).call (Live.nat 2 h3.plus)).call h14)
    exact Live.close (h1.lam (h3.lam (h16.call (Live.nat 1 h3.plus))))
  decide

theorem Built.sim_Exchange_hub : Built (@TreeColors.Exchange.hub) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := h2.arr (((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2).arr h2)
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h12 := Area.nat.localize h9.plus
    let h14 := (Area.sim_Desk_Cmd.localize h9.plus).arr (h12.arr h12)
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.here
    let h20 := Live.nat 2 h16.plus
    let h22 := Live.nat 0 h16.plus
    let h23 := (((Built.mod.localize h16.plus).call h17).call h20).is h22
    let h26 := (((h6.here).down h9).down h14).down h16
    let h28 := ((h9.here).down h14).down h16
    let h30 := (h14.here).down h16
    let h32 := ((h26.call h28).call h30).call h17
    let h39 := Area.sim_Desk_Cmd.localize h16.plus
    let h41 := Area.nat.localize h39.plus
    let h42 := h41.here
    let h44 := (h39.here).down h41
    let h48 := (h17.down h39).down h41
    let h49 := (((Built.sim_Exchange_address.localize h41.plus).call h44).call h42).is h48
    let h56 := (h30.down h39).down h41
    let h60 := (h56.call h44).call h42
    let h62 := h49.imp ((((((h26.down h39).down h41).call ((h28.down h39).down h41)).call h56).call h48).is h60)
    let h72 := (h39.every (h41.every h62)).and ((h23.neg).imp ((h39.every (h41.every (h49.neg))).imp (h32.is h22)))
    let h74 := h16.every ((h23.imp (h32.is (h28.call (((Built.div.localize h16.plus).call h17).call h20)))).and h72)
    refine Live.close (Live.solve (h6.lam (h9.every (h14.every h74))) ?_)
    intro _ g
    dsimp only
    constructor
    · intro h
      funext f u i
      by_cases p : i%2=0
      · rw [TreeColors.Exchange.hub,ite_eq_left p]
        exact ((h f u i).1 p).symm
      by_cases q : ∃ a : TreeColors.Desk.Cmd × Nat, TreeColors.Exchange.address a.1 a.2 = i
      · obtain ⟨⟨x,j⟩,rfl⟩ := q
        exact (TreeColors.Exchange.lookup f u x j).trans ((h f u _).2.1 x j rfl).symm
      rw [TreeColors.Exchange.hub,ite_eq_right p,dite_eq_right q]
      exact ((h f u i).2.2 p (fun x j e => q ⟨(x,j),e⟩)).symm
    rintro rfl f u i
    refine ⟨fun p => ?_,fun x j e => ?_,fun p q => ?_⟩
    · rw [TreeColors.Exchange.hub,ite_eq_left p]
    · subst i;exact TreeColors.Exchange.lookup f u x j
    rw [TreeColors.Exchange.hub,ite_eq_right p,dite_eq_right]
    rintro ⟨⟨x,j⟩,e⟩
    exact q x j e
  decide

theorem Built.sim_Infill_gap : Built (@TreeColors.Infill.gap) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h11 := Built.less.localize h9.plus
    let h13 := h11.call (Live.nat 0 h9.plus)
    let h15 := ((h5.here).down h7).down h9
    let h17 := Built.upto.localize h9.plus
    let h22 := ((((h1.here).down h3).down h5).down h7).down h9
    let h27 := Built.mul.localize h9.plus
    let h36 := (h27.call h15).call ((h7.here).down h9)
    let h37 := (h11.call ((h27.call ((((h3.here).down h5).down h7).down h9)).call h10)).call h36
    let h40 := ((h17.call h15).call h22).and ((h13.call h10).and (((h17.call h10).call h22).and h37))
    exact Live.close (h1.lam (h3.lam (h5.lam (h7.lam (h9.lam ((h13.call h15).and h40))))))
  decide

theorem Built.sim_Infill_fits : Built (@TreeColors.Infill.fits) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h13 := Built.less.localize h11.plus
    let h17 := Built.mul.localize h11.plus
    let h31 := (h9.here).down h11
    let h32 := (h17.call (((((h3.here).down h5).down h7).down h9).down h11)).call h31
    let h33 := (h13.call ((h17.call ((((((h1.here).down h3).down h5).down h7).down h9).down h11)).call h12)).call h32
    let h43 := (h17.call ((((h5.here).down h7).down h9).down h11)).call h12
    let h45 := h33.and ((h13.call ((h17.call (((h7.here).down h9).down h11)).call h31)).call h43)
    let h51 := h3.lam (h5.lam (h7.lam (h9.lam (h11.lam (((h13.call (Live.nat 0 h11.plus)).call h12).and h45)))))
    exact Live.close (h1.lam h51)
  decide

theorem Built.sim_Infill_coversAll : Built (@TreeColors.Infill.coversAll) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h18 := (((((h1.here).down h3).down h5).down h7).down h9).down h11
    let h22 := (((h5.here).down h7).down h9).down h11
    let h25 := ((h7.here).down h9).down h11
    let h27 := (h9.here).down h11
    let h30 := Area.nat.localize h11.plus
    let h32 := Area.nat.localize h30.plus
    let h33 := h32.here
    let h41 := ((((((h3.here).down h5).down h7).down h9).down h11).down h30).down h32
    let h48 := (h25.down h30).down h32
    let h51 := (h27.down h30).down h32
    let h52 := (((Built.sim_Infill_fits.localize h32.plus).call ((h22.down h30).down h32)).call h48).call h51
    let h58 := ((h52.call ((h12.down h30).down h32)).call ((h30.here).down h32)).call h33
    let h61 := h30.any (h32.any ((((Built.upto.localize h32.plus).call h33).call h41).and h58))
    let h62 := ((((((Built.sim_Infill_gap.localize h11.plus).call h18).call h22).call h25).call h27).call h12).imp h61
    exact Live.close (h1.lam (h3.lam (h5.every (h7.every (h9.every (h11.every h62))))))
  decide

theorem Built.sim_Infill_enough : Built (@TreeColors.Infill.enough) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h23 := (h17.call h9).imp (((Built.sim_Infill_coversAll.localize h8.plus).call h9).call ((h6.here).down h8))
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every h23))))
  decide

theorem Built.sim_Infill_price : Built (@TreeColors.Infill.price) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Infill_enough.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Levels_calls : Built (@TreeColors.Levels.calls) (10000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h7 := (h2.arr h2).arr (h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2))
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.arr h13
    let h15 := h14.here
    let h22 := ((((h7.here).down h11).down h14).call ((h11.here).down h14)).call h15
    exact Live.close (h7.lam (h11.lam (h14.lam (((Built.sim_Exchange_hub.localize h14.plus).call h15).call h22))))
  decide

theorem Built.sim_Levels_seasons : Built (@TreeColors.Levels.seasons) (100000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h7 := (h2.arr h2).arr (h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2))
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.arr h13
    let h16 := Area.nat.localize h14.plus
    let h20 := ((h11.here).down h14).down h16
    let h26 := ((Built.sim_Levels_calls.localize h16.plus).call ((((h7.here).down h11).down h14).down h16)).call h20
    let h31 := (Built.add.localize h16.plus).call ((h20.call (h26.call ((h14.here).down h16))).call (h16.here))
    exact Live.close (h7.lam (h11.lam (h14.lam (h16.lam (h31.call (Live.nat 1 h16.plus))))))
  decide

theorem Built.sim_Levels_react : Built (@TreeColors.Levels.react) (1000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h7 := (h2.arr h2).arr (h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2))
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h12 := h11.arr h11
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.arr h14
    let h16 := h15.arr h15
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.arr h18
    let h21 := Area.nat.localize h19.plus
    let h22 := h21.here
    let h23 := Area.nat.localize h21.plus
    let h30 := ((h16.here).down h19).down h21
    let h32 := (Live.sim_repeatOp (h23.arr h23)).call (((((h12.here).down h16).down h19).down h21).call h30)
    let h38 := (Built.sim_Levels_seasons.localize h21.plus).call (((((h7.here).down h12).down h16).down h19).down h21)
    let h40 := (h19.here).down h21
    let h48 := h16.lam (h19.lam (h21.lam (((h32.call (((h38.call h30).call h40).call h22)).call h40).call h22)))
    exact Live.close (h7.lam (h12.lam h48))
  decide

theorem Built.sim_Levels_agenda : Built (@TreeColors.Levels.agenda) (10000000000000000000000000000000000000) := by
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
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.arr h12
    let h14 := h13.arr h13
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.arr h16
    let h19 := Area.sim_Desk_Cmd.localize h17.plus
    let h22 := (h17.here).down h19
    let h27 := ((((h5.here).down h10).down h14).down h17).down h19
    let h32 := (((h10.here).down h14).down h17).down h19
    let h33 := ((((Built.sim_Levels_planned.localize h19.plus).call h22).call h27).call (h19.here)).call h32
    exact Live.close (h5.lam (h10.lam (h14.lam (h17.lam (h19.lam ((h33.call (((h14.here).down h17).down h19)).call h22))))))
  decide

theorem Built.sim_Levels_mobilize : Built (@TreeColors.Levels.mobilize) (100000000000000000000000000000000000000) := by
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
    let h11 := h10.here
    let h14 := (h5.here).down h10
    let h16 := ((Built.sim_Levels_agenda.localize h10.plus).call h14).call h11
    exact Live.close (h5.lam (h10.lam (((Built.sim_Levels_react.localize h10.plus).call h16).call (h14.call h11))))
  decide

theorem Built.sim_Levels_engine86 : Built (@TreeColors.Levels.engine86) (1000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine85.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_mobilize.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control86 : Built (@TreeColors.Levels.control86) (10000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control85.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine86.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Infill_run : Built (@TreeColors.Infill.run) (10000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Infill_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Slots_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control86.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide
end
end Kinetic

/- KineticArchives -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Drops_Can : Built (@TreeColors.Drops.Can) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h11 := h7.arr (h7.arr (h7.arr (Area.prop.localize h5.plus)))
    let h12 := h11.here
    let h13 := Area.nat.localize h11.plus
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.here
    let h18 := (h12.down h13).down h15
    let h19 := (h13.here).down h15
    let h26 := Area.nat.localize h15.plus
    let h28 := Area.nat.localize h26.plus
    let h29 := h28.here
    let h31 := (h18.down h26).down h28
    let h33 := (h19.down h26).down h28
    let h36 := (h16.down h26).down h28
    let h38 := (h26.here).down h28
    let h40 := Built.add.localize h28.plus
    let h42 := Live.nat 1 h28.plus
    let h44 := h31.call ((h40.call h33).call h42)
    let h54 := (h44.call ((h40.call h36).call h42)).call ((h40.call ((h40.call h38).call h29)).call h42)
    let h58 := h26.every (h28.every ((((h31.call h33).call h36).call h38).imp (((h44.call h36).call h29).imp h54)))
    let h68 := (h5.here).down h11
    let h69 := ((h12.call ((((h1.here).down h3).down h5).down h11)).call (((h3.here).down h5).down h11)).call h68
    let h70 := (h13.every (h15.every h58)).imp h69
    let h72 := h11.every ((h13.every (h15.every (((h18.call h19).call h16).call (Live.nat 0 h15.plus)))).imp h70)
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.lam h72))) ?_)
    intro _
    funext b0 b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Drops.Can) (@TreeColors.Drops.Can.done) (@TreeColors.Drops.Can.test)
    intro m r h0 h1
    induction m with
    | @done x0 x1 => exact h0 x0 x1
    | @test x0 x1 x2 x3 _x4 _x5 ih0 ih1 => exact h1 x0 x1 x2 x3 ih0 ih1
  decide

theorem Built.sim_Drops_coversAll : Built (@TreeColors.Drops.coversAll) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h23 := ((Built.add.localize h8.plus).call h16).call (Live.nat 1 h8.plus)
    let h27 := (((Built.sim_Drops_Can.localize h8.plus).call h23).call ((h6.here).down h8)).call h9
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every ((h17.call h9).imp h27)))))
  decide

theorem Built.sim_Drops_price : Built (@TreeColors.Drops.price) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Drops_coversAll.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Levels_launch : Built (@TreeColors.Levels.launch) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.arr h7
    let h10 := h6.arr (h8.arr h8)
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.arr h12
    let h14 := h13.arr h13
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.arr h16
    let h19 := Area.nat.localize h17.plus
    let h20 := h19.here
    let h26 := ((h14.here).down h17).down h19
    let h32 := (h17.here).down h19
    let h35 := (h26.call (((((((h4.here).down h10).down h14).down h17).down h19).call h26).call h32)).call h20
    let h38 := ((Built.add.localize h19.plus).call h35).call (Live.nat 1 h19.plus)
    let h43 := h19.lam ((((((((h10.here).down h14).down h17).down h19).call h38).call h26).call h32).call h20)
    exact Live.close (h4.lam (h10.lam (h14.lam (h17.lam h43))))
  decide

theorem Built.sim_Levels_boost : Built (@TreeColors.Levels.boost) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.arr h7
    let h9 := h8.arr h8
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.arr h13
    let h15 := h14.arr h14
    let h16 := h15.arr h15
    let h17 := h16.arr h16
    let h19 := Area.nat.localize h17.plus
    let h20 := h19.arr h19
    let h21 := h20.arr h20
    let h22 := h21.arr h21
    let h29 := Area.nat.localize h22.plus
    let h31 := Area.nat.localize h29.plus
    let h32 := h31.arr h31
    let h33 := h32.arr h32
    let h34 := h33.arr h33
    let h41 := ((Live.sim_repeatOp (h34.arr h34)).call ((((h11.here).down h17).down h22).down h29)).call (h29.here)
    let h47 := h29.lam ((h41.call (((h17.here).down h22).down h29)).call ((h22.here).down h29))
    let h48 := ((Built.sim_Levels_launch.localize h22.plus).call ((((h4.here).down h11).down h17).down h22)).call h47
    exact Live.close (h4.lam (h11.lam (h17.lam (h22.lam h48))))
  decide

theorem Built.sim_Archives_answer : Built (@TreeColors.Archives.answer) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h5 := h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h10 := Area.sim_Desk_Cmd.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.here
    let h18 := ((h8.here).down h10).down h12
    let h19 := h18.down h14
    let h21 := (h10.here).down h12
    let h22 := h21.down h14
    let h24 := h13.down h14
    let h26 := ((((Built.sim_Desk_Solves.localize h14.plus).call h19).call h22).call h24).call h15
    let h29 := (((h5.here).down h8).down h10).down h12
    let h45 := ((h14.any h26).neg).imp ((((h29.call h18).call h21).call h13).is (Live.nat 0 h12.plus))
    let h46 := (h14.every (h26.imp (((((h29.down h14).call h19).call h22).call h24).is (h15.succ)))).and h45
    refine Live.close (Live.solve (h5.lam (h8.every (h10.every (h12.every h46)))) ?_)
    intro _ g
    dsimp only
    have r (f p n) : TreeColors.Archives.answer f p n =
        TreeColors.Archives.table f (TreeColors.Exchange.address p n) :=
      (TreeColors.Exchange.lookup _ _ _ _).symm
    constructor
    · intro h
      funext f p n
      rw [r]
      by_cases t : ∃ y, TreeColors.Desk.Solves f p n y
      · obtain ⟨v,a⟩ := t
        exact (TreeColors.Archives.returned.mpr a).trans ((h f p n).1 v a).symm
      exact (TreeColors.Archives.noAnswer.mpr t).trans ((h f p n).2 t).symm
    rintro rfl f p n
    rw [r]
    exact ⟨fun _ a => TreeColors.Archives.returned.mpr a,TreeColors.Archives.noAnswer.mpr⟩
  decide

theorem Built.sim_Archives_table : Built (@TreeColors.Archives.table) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.here
    let h7 := (Built.sim_Archives_answer.localize h2.plus).call h3
    exact Live.close (h2.lam (((Built.sim_Exchange_hub.localize h2.plus).call h3).call h7))
  decide

theorem Built.sim_Archives_archive : Built (@TreeColors.Archives.archive) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h5 := h2.arr ((Area.sim_Levels_Plan.localize (fun _ : Unit => digit 0)).arr h2)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h9 := h8.here
    let h10 := (h5.here).down h8
    let h15 := (Built.sim_Archives_table.localize h8.plus).call h9
    let h20 := (Area.nat.localize h8.plus).arr (Area.sim_Levels_Plan.localize h8.plus)
    let h21 := h20.here
    let h22 := h10.down h20
    let h23 := h9.down h20
    let h31 := Area.sim_Desk_Cmd.localize h20.plus
    let h40 := (Built.sub.localize h31.plus).call ((Built.sim_Desk_depth.localize h31.plus).call (h31.here))
    let h44 := ((h22.down h31).call (h23.down h31)).call ((h21.down h31).call (h40.call (Live.nat 1 h31.plus)))
    let h46 := ((Built.sim_Exchange_hub.localize h20.plus).call h23).call (h31.lam h44)
    let h47 := (Built.sim_Archives_table.localize h20.plus).call h46
    let h49 := h20.every (((h22.call h23).call ((Built.sim_Levels_Plan_fan.localize h20.plus).call h21)).is h47)
    let h50 := h8.every h49
    let h52 := h5.lam ((h8.every (((h10.call h9).call (Built.sim_Levels_Plan_bud.localize h8.plus)).is h15)).and h50)
    refine Live.close (Live.solve h52 ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g p
      induction p with
      | bud => exact (a g).symm
      | fan c ih => rw [TreeColors.Archives.archive,b];simp only [ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Archives.archive.eq_1,@TreeColors.Archives.archive.eq_2⟩
  decide

theorem Built.sim_Archives_catalogue : Built (@TreeColors.Archives.catalogue) (100000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h7 := (h2.arr h2).arr (h2.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h2))
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.arr h13
    let h16 := Area.sim_Desk_Cmd.localize h14.plus
    let h25 := ((h11.here).down h14).down h16
    let h26 := ((Built.sim_Levels_calls.localize h16.plus).call ((((h7.here).down h11).down h14).down h16)).call h25
    let h28 := h26.call ((h14.here).down h16)
    let h32 := ((Built.sim_Blueprints_plan.localize h16.plus).call h28).call (h16.here)
    let h36 := h11.lam (h14.lam (h16.lam (((Built.sim_Archives_archive.localize h16.plus).call h28).call h32)))
    exact Live.close (h7.lam h36)
  decide

theorem Built.sim_Levels_directory : Built (@TreeColors.Levels.directory) (1000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h3 := Built.sim_Levels_engine85.localize (fun _ : Unit => digit 0)
    let h5 := Built.sim_Levels_control85.localize (fun _ : Unit => digit 0)
    let h6 := ((Built.sim_Levels_agenda.localize (fun _ : Unit => digit 0)).call h3).call h5
    exact Live.close ((Built.sim_Levels_calls.localize (fun _ : Unit => digit 0)).call h6)
  decide

theorem Built.sim_Levels_source87 : Built (@TreeColors.Levels.source87) (10000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h7 := h6.here
    let h10 := (h3.here).down h6
    let h12 := ((Built.sim_Levels_directory.localize h6.plus).call h10).call h7
    let h18 := Built.sim_Levels_control85.localize h6.plus
    let h19 := ((Built.sim_Levels_agenda.localize h6.plus).call (Built.sim_Levels_engine85.localize h6.plus)).call h18
    let h22 := (((Built.sim_Archives_catalogue.localize h6.plus).call h19).call h10).call h7
    exact Live.close (h3.lam (h6.lam (((Built.sim_Exchange_hub.localize h6.plus).call h12).call h22)))
  decide

theorem Built.sim_Levels_engine87 : Built (@TreeColors.Levels.engine87) (100000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source87.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_mobilize.localize (fun _ : Unit => digit 0)
    let h6 := Built.sim_Levels_engine86.localize (fun _ : Unit => digit 0)
    exact Live.close ((((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4).call h6)
  decide

theorem Built.sim_Levels_control87 : Built (@TreeColors.Levels.control87) (1000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control86.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine87.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Drops_run : Built (@TreeColors.Drops.run) (10000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Drops_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Infill_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control87.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide
end
end Kinetic

/- KineticWeave -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Levels_growth87 : Built (@TreeColors.Levels.growth87) (100000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source87.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_mobilize.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_OwnCode_decode : Built (@TreeColors.OwnCode.decode) (100000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0))
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h7 := Area.sim_Desk_Cmd.localize h5.plus
    let h8 := h7.here
    let h11 := h6.down h7
    let h12 := ((Built.sim_Exchange_code.localize h7.plus).call h8).is h11
    let h13 := (h3.here).down h5
    let h24 := ((h7.any h12).neg).imp ((h13.call h6).is (Built.sim_Desk_Cmd_reset.localize h5.plus))
    refine Live.close (Live.solve (h3.lam (h5.every ((h7.every (h12.imp (((h13.down h7).call h11).is h8))).and h24))) ?_)
    intro _ g
    dsimp only
    constructor
    · intro h
      funext i
      by_cases w : ∃ p, TreeColors.Exchange.code p = i
      · obtain ⟨p,rfl⟩ := w
        exact (TreeColors.OwnCode.back p).trans ((h _).1 p rfl).symm
      rw [TreeColors.OwnCode.decode,dite_eq_right w]
      exact ((h _).2 w).symm
    rintro rfl i
    refine ⟨fun p e => ?_,fun w => ?_⟩
    · subst i;exact TreeColors.OwnCode.back p
    rw [TreeColors.OwnCode.decode,dite_eq_right w]
  decide

theorem Built.sim_OwnCode_bit : Built (@TreeColors.OwnCode.bit) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h10 := (Built.sim_OwnCode_decode.localize h4.plus).call h5
    let h13 := Live.nat 0 h4.plus
    let h14 := ((((Built.sim_Desk_Solves.localize h4.plus).call ((h2.here).down h4)).call h10).call h5).call h13
    exact Live.close (h2.lam (h4.lam (h14.ite (Live.nat 1 h4.plus) h13)))
  decide

theorem Built.sim_OwnCode_newRow : Built (@TreeColors.OwnCode.newRow) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h8 := Live.nat 2 h4.plus
    let h12 := (h2.here).down h4
    let h15 := ((Built.div.localize h4.plus).call h5).call h8
    let h19 := ((Built.sim_OwnCode_bit.localize h4.plus).call h12).call h15
    let h20 := ((((Built.mod.localize h4.plus).call h5).call h8).is (Live.nat 0 h4.plus)).ite (h12.call h15) h19
    exact Live.close (h2.lam (h4.lam h20))
  decide

theorem Built.sim_OwnCode_stages : Built (@TreeColors.OwnCode.stages) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h11 := ((Live.sim_repeatOp (h6.arr h6)).call (Built.sim_OwnCode_newRow.localize h4.plus)).call (h4.here)
    exact Live.close (h2.lam (h4.lam (h11.call ((h2.here).down h4))))
  decide

theorem Built.sim_OwnCode_slot : Built (@TreeColors.OwnCode.slot) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h7 := (h3.here).down h5
    let h14 := ((Built.mul.localize h5.plus).call h6).call (Live.nat 2 h5.plus)
    let h17 := Area.nat.localize h5.plus
    let h18 := h17.here
    let h19 := h7.down h17
    let h22 := h6.down h17
    let h30 := ((Built.mul.localize h17.plus).call ((h19.call h18).call h22)).call (Live.nat 2 h17.plus)
    let h33 := ((Built.add.localize h17.plus).call h30).call (Live.nat 1 h17.plus)
    let h36 := h5.every (h17.every (((h19.call (h18.succ)).call h22).is h33))
    refine Live.close (Live.solve (h3.lam ((h5.every (((h7.call (Live.nat 0 h5.plus)).call h6).is h14)).and h36)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m a1
      induction m generalizing a1 with
      | zero => rw [TreeColors.OwnCode.slot.eq_1,t0];rfl
      | succ m ih => rw [TreeColors.OwnCode.slot.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.OwnCode.slot.eq_1,@TreeColors.OwnCode.slot.eq_2⟩
  decide

theorem Built.sim_OwnCode_weave : Built (@TreeColors.OwnCode.weave) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := (h1.arr h2).arr h2
    let h6 := Area.nat.localize h4.plus
    let h8 := h6.arr (h6.arr h6)
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h12 := Area.nat.localize h10.plus
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.here
    let h17 := (h12.here).down h14
    let h21 := (h11.down h12).down h14
    let h22 := (((Built.sim_OwnCode_slot.localize h14.plus).call h17).call h15).is h21
    let h24 := ((h4.here).down h8).down h10
    let h27 := (h8.here).down h10
    let h29 := (h27.down h12).down h14
    let h36 := h14.every (h22.imp (((((h24.down h12).down h14).call h29).call h21).is ((h29.call h17).call h15)))
    let h45 := (h12.every (h14.every (h22.neg))).imp (((h24.call h27).call h11).is (Live.nat 0 h10.plus))
    refine Live.close (Live.solve (h4.lam (h8.every (h10.every ((h12.every h36).and h45)))) ?_)
    intro _ g
    dsimp only
    constructor
    · intro h
      funext f i
      by_cases w : ∃ t : Nat × Nat, TreeColors.OwnCode.slot t.1 t.2 = i
      · obtain ⟨⟨k,x⟩,rfl⟩ := w
        exact (TreeColors.OwnCode.readWeave f k x).trans ((h f _).1 k x rfl).symm
      rw [TreeColors.OwnCode.weave,dite_eq_right w]
      exact ((h f i).2 (fun k x e => w ⟨(k,x),e⟩)).symm
    rintro rfl f i
    refine ⟨fun k x e => ?_,fun w => ?_⟩
    · subst i;exact TreeColors.OwnCode.readWeave f k x
    rw [TreeColors.OwnCode.weave,dite_eq_right]
    rintro ⟨⟨k,x⟩,e⟩
    exact w k x e
  decide

theorem Built.sim_OwnCode_all : Built (@TreeColors.OwnCode.all) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := (Built.sim_OwnCode_stages.localize h2.plus).call (h2.here)
    exact Live.close (h2.lam ((Built.sim_OwnCode_weave.localize h2.plus).call h6))
  decide

theorem Built.sim_Levels_source88 : Built (@TreeColors.Levels.source88) (10000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h12 := ((Built.sim_Levels_source87.localize h6.plus).call ((h3.here).down h6)).call (h6.here)
    exact Live.close (h3.lam (h6.lam ((Built.sim_OwnCode_all.localize h6.plus).call h12)))
  decide

theorem Built.sim_Levels_growth88 : Built (@TreeColors.Levels.growth88) (100000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source88.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_growth87.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_engine88 : Built (@TreeColors.Levels.engine88) (1000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine87.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_growth88.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control88 : Built (@TreeColors.Levels.control88) (10000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control87.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine88.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_OwnCode_Time : Built (@TreeColors.OwnCode.Time) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.sim_Desk_Cmd.localize h2.plus
    let h7 := (Area.nat.localize h4.plus).list
    let h10 := (Area.nat.localize h7.plus).list
    let h12 := Area.nat.localize h10.plus
    let h15 := Area.nat.localize h12.plus
    let h16 := h15.list
    let h21 := (Area.sim_Desk_Cmd.localize h12.plus).arr (h16.arr (h16.arr (h15.arr (Area.prop.localize h12.plus))))
    let h22 := h21.here
    let h23 := Area.nat.localize h21.plus
    let h24 := h23.list
    let h30 := Area.nat.localize h24.plus
    let h35 := ((Live.cons h30).call (Live.nat 0 h24.plus)).call (Live.nil h30)
    let h36 := (((h22.down h24).call (Built.sim_Desk_Cmd_reset.localize h24.plus)).call (h24.here)).call h35
    let h40 := h23.here
    let h41 := Area.nat.localize h23.plus
    let h42 := h41.list
    let h43 := h42.here
    let h44 := h22.down h23
    let h45 := h44.down h42
    let h49 := Live.cons (Area.nat.localize h42.plus)
    let h50 := h40.down h42
    let h51 := h49.call h50
    let h52 := h51.call h43
    let h61 := ((((((((h2.here).down h4).down h7).down h10).down h12).down h21).down h23).down h42).call h50
    let h64 := ((h45.call (Built.sim_Desk_Cmd_ask.localize h42.plus)).call h52).call ((h49.call h61).call h43)
    let h65 := Live.nat 1 h42.plus
    let h76 := (h49.call (((Built.add.localize h42.plus).call h50).call h65)).call h43
    let h79 := h42.every ((((h45.call (Built.sim_Desk_Cmd_inc.localize h42.plus)).call h52).call h76).call h65)
    let h88 := (h49.call (((Built.sub.localize h42.plus).call h50).call h65)).call h43
    let h91 := h42.every ((((h45.call (Built.sim_Desk_Cmd_dec.localize h42.plus)).call h52).call h88).call h65)
    let h98 := (((h45.call (Built.sim_Desk_Cmd_dup.localize h42.plus)).call h52).call (h51.call h52)).call h65
    let h106 := h42.every ((((h45.call (Built.sim_Desk_Cmd_del.localize h42.plus)).call h52).call h43).call h65)
    let h110 := (Area.nat.localize h41.plus).list
    let h111 := h110.here
    let h113 := (h44.down h41).down h110
    let h117 := Live.cons (Area.nat.localize h110.plus)
    let h119 := (h40.down h41).down h110
    let h120 := h117.call h119
    let h121 := (h41.here).down h110
    let h122 := h117.call h121
    let h124 := h120.call (h122.call h111)
    let h128 := ((h113.call (Built.sim_Desk_Cmd_swap.localize h110.plus)).call h124).call (h122.call (h120.call h111))
    let h129 := Live.nat 1 h110.plus
    let h141 := (h117.call (((Built.sub.localize h110.plus).call h121).call h119)).call h111
    let h144 := h110.every ((((h113.call (Built.sim_Desk_Cmd_sub.localize h110.plus)).call h124).call h141).call h129)
    let h147 := Area.sim_Desk_Cmd.localize h21.plus
    let h148 := h147.here
    let h149 := Area.sim_Desk_Cmd.localize h147.plus
    let h152 := (Area.nat.localize h149.plus).list
    let h155 := (Area.nat.localize h152.plus).list
    let h158 := (Area.nat.localize h155.plus).list
    let h160 := Area.nat.localize h158.plus
    let h162 := Area.nat.localize h160.plus
    let h163 := h162.here
    let h164 := h22.down h147
    let h170 := (((((h164.down h149).down h152).down h155).down h158).down h160).down h162
    let h176 := (((((h148.down h149).down h152).down h155).down h158).down h160).down h162
    let h181 := ((((h152.here).down h155).down h158).down h160).down h162
    let h185 := (((h155.here).down h158).down h160).down h162
    let h187 := (h160.here).down h162
    let h193 := (((((h149.here).down h152).down h155).down h158).down h160).down h162
    let h197 := ((h158.here).down h160).down h162
    let h205 := ((h170.call (((Built.sim_Desk_Cmd_seq.localize h162.plus).call h176).call h193)).call h181).call h197
    let h206 := Built.add.localize h162.plus
    let h212 := h205.call ((h206.call ((h206.call h187).call h163)).call (Live.nat 1 h162.plus))
    let h213 := ((((h170.call h193).call h185).call h197).call h163).imp h212
    let h217 := h158.every (h160.every (h162.every (((((h170.call h176).call h181).call h185).call h187).imp h213)))
    let h222 := Area.nat.localize h147.plus
    let h223 := h222.here
    let h224 := Area.nat.localize h222.plus
    let h227 := (Area.nat.localize h224.plus).list
    let h229 := Area.nat.localize h227.plus
    let h230 := h229.here
    let h231 := h164.down h222
    let h234 := ((h231.down h224).down h227).down h229
    let h235 := h148.down h222
    let h238 := ((h235.down h224).down h227).down h229
    let h240 := Area.nat.localize h229.plus
    let h241 := Live.cons h240
    let h245 := h241.call (((h223.down h224).down h227).down h229)
    let h246 := Live.nil h240
    let h251 := h241.call (((h224.here).down h227).down h229)
    let h258 := (h227.here).down h229
    let h261 := h251.call h258
    let h262 := ((h234.call ((Built.sim_Desk_Cmd_call.localize h229.plus).call h238)).call (h245.call h258)).call h261
    let h267 := h262.call (((Built.add.localize h229.plus).call h230).call (Live.nat 1 h229.plus))
    let h269 := h229.every (((((h234.call h238).call (h245.call h246)).call (h251.call h246)).call h230).imp h267)
    let h274 := h222.list
    let h285 := ((Live.cons (Area.nat.localize h274.plus)).call (Live.nat 0 h274.plus)).call (h274.here)
    let h286 := ((h164.down h274).call ((Built.sim_Desk_Cmd_loop.localize h274.plus).call (h148.down h274))).call h285
    let h292 := h224.list
    let h295 := (Area.nat.localize h292.plus).list
    let h298 := (Area.nat.localize h295.plus).list
    let h300 := Area.nat.localize h298.plus
    let h302 := Area.nat.localize h300.plus
    let h303 := h302.here
    let h308 := ((((h231.down h292).down h295).down h298).down h300).down h302
    let h313 := ((((h235.down h292).down h295).down h298).down h300).down h302
    let h317 := Built.add.localize h302.plus
    let h324 := Live.nat 1 h302.plus
    let h325 := (h317.call (((((h223.down h292).down h295).down h298).down h300).down h302)).call h324
    let h330 := ((((h292.here).down h295).down h298).down h300).down h302
    let h331 := ((Live.cons (Area.nat.localize h302.plus)).call h325).call h330
    let h335 := (((h295.here).down h298).down h300).down h302
    let h337 := (h300.here).down h302
    let h341 := h308.call ((Built.sim_Desk_Cmd_loop.localize h302.plus).call h313)
    let h344 := ((h298.here).down h300).down h302
    let h353 := ((h341.call h331).call h344).call ((h317.call ((h317.call h337).call h303)).call h324)
    let h354 := (((h341.call h335).call h344).call h303).imp h353
    let h358 := h298.every (h300.every (h302.every (((((h308.call h313).call h331).call h335).call h337).imp h354)))
    let h370 := (((h7.here).down h10).down h12).down h21
    let h373 := ((h10.here).down h12).down h21
    let h375 := (h12.here).down h21
    let h376 := (((h22.call (((((h4.here).down h7).down h10).down h12).down h21)).call h370).call h373).call h375
    let h377 := (h147.every (h222.every (h292.every (h295.every h358)))).imp h376
    let h378 := (h147.every (h274.every ((h286.call h285).call (Live.nat 1 h274.plus)))).imp h377
    let h379 := (h147.every (h222.every (h224.every (h227.every h269)))).imp h378
    let h381 := (h23.every (h41.every h144)).imp ((h147.every (h149.every (h152.every (h155.every h217)))).imp h379)
    let h383 := (h23.every h106).imp ((h23.every (h41.every (h110.every (h128.call h129)))).imp h381)
    let h386 := (h23.every h79).imp ((h23.every h91).imp ((h23.every (h42.every h98)).imp h383))
    let h388 := (h24.every (h36.call (Live.nat 1 h24.plus))).imp ((h23.every (h42.every (h64.call h65))).imp h386)
    refine Live.close (Live.congr (h2.lam (h4.lam (h7.lam (h10.lam (h12.lam (h21.every h388)))))) ?_)
    intro _
    funext b0 b1 b2 b3 b4
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.OwnCode.Time b0) (@TreeColors.OwnCode.Time.reset b0) (@TreeColors.OwnCode.Time.ask
        b0) (@TreeColors.OwnCode.Time.inc b0) (@TreeColors.OwnCode.Time.dec b0) (@TreeColors.OwnCode.Time.dup b0)
        (@TreeColors.OwnCode.Time.del b0) (@TreeColors.OwnCode.Time.swap b0) (@TreeColors.OwnCode.Time.sub b0)
        (@TreeColors.OwnCode.Time.seq b0) (@TreeColors.OwnCode.Time.call b0) (@TreeColors.OwnCode.Time.done b0)
        (@TreeColors.OwnCode.Time.more b0)
    intro m r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    induction m with
    | @reset x0 => exact h0 x0
    | @ask x0 x1 => exact h1 x0 x1
    | @inc x0 x1 => exact h2 x0 x1
    | @dec x0 x1 => exact h3 x0 x1
    | @dup x0 x1 => exact h4 x0 x1
    | @del x0 x1 => exact h5 x0 x1
    | @swap x0 x1 x2 => exact h6 x0 x1 x2
    | @sub x0 x1 x2 => exact h7 x0 x1 x2
    | @seq x0 x1 x2 x3 x4 x5 x6 _x7 _x8 ih0 ih1 => exact h8 x0 x1 x2 x3 x4 x5 x6 ih0 ih1
    | @call x0 x1 x2 x3 x4 _x5 ih0 => exact h9 x0 x1 x2 x3 x4 ih0
    | @done x0 x1 => exact h10 x0 x1
    | @more x0 x1 x2 x3 x4 x5 x6 _x7 _x8 ih0 ih1 => exact h11 x0 x1 x2 x3 x4 x5 x6 ih0 ih1
  decide

theorem Built.sim_OwnCode_seen : Built (@TreeColors.OwnCode.seen) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h21 := (h6.here).down h8
    let h22 := (Built.sim_OwnCode_decode.localize h8.plus).call h21
    let h23 := ((Built.sim_OwnCode_Time.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h22
    let h24 := Area.nat.localize h8.plus
    let h25 := Live.cons h24
    let h27 := Live.nil h24
    let h34 := ((h23.call ((h25.call h21).call h27)).call ((h25.call (Live.nat 0 h8.plus)).call h27)).call h9
    let h37 := h6.lam (h8.any ((((Built.upto.localize h8.plus).call h9).call (((h4.here).down h6).down h8)).and h34))
    exact Live.close (h2.lam (h4.lam h37))
  decide

theorem Built.sim_OwnCode_guess : Built (@TreeColors.OwnCode.guess) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h13 := ((Built.sim_OwnCode_seen.localize h6.plus).call (((h2.here).down h4).down h6)).call ((h4.here).down h6)
    exact Live.close (h2.lam (h4.lam (h6.lam ((h13.call (h6.here)).ite (Live.nat 1 h6.plus) (Live.nat 0 h6.plus)))))
  decide

theorem Built.sim_OwnCode_stable : Built (@TreeColors.OwnCode.stable) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Desk_Cmd.localize h6.plus
    let h9 := h8.here
    let h19 := ((Built.mul.localize h8.plus).call (Live.nat 2 h8.plus)).call (((h4.here).down h6).down h8)
    let h20 := ((Built.upto.localize h8.plus).call ((Built.sim_Desk_depth.localize h8.plus).call h9)).call h19
    let h21 := Area.nat.localize h8.plus
    let h22 := h21.here
    let h32 := ((((h2.here).down h4).down h6).down h8).down h21
    let h37 := (Built.sim_Exchange_code.localize h21.plus).call (h9.down h21)
    let h41 := ((Built.sim_OwnCode_bit.localize h21.plus).call h32).call h37
    let h42 := ((((Built.sim_OwnCode_guess.localize h21.plus).call h32).call h22).call h37).is h41
    let h44 := h21.every ((((Built.upto.localize h21.plus).call (((h6.here).down h8).down h21)).call h22).imp h42)
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every (h20.imp h44)))))
  decide

theorem Built.sim_OwnCode_settle : Built (@TreeColors.OwnCode.settle) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_OwnCode_stable.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_OwnCode_run : Built (@TreeColors.OwnCode.run) (1000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_OwnCode_settle.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Drops_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control88.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide
end
end Kinetic

/- KineticTaken -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Deletion_correct : Built (@TreeColors.Deletion.correct) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    refine Live.close (Live.congr (h1.lam (h3.lam (((Built.less.localize h3.plus).call ((h1.here).down h3)).call (h3.here)))) ?_)
    intro _
    funext a b
    exact propext TreeColors.Deletion.sharp.symm
  decide

theorem Built.sim_Deletion_supports : Built (@TreeColors.Deletion.supports) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h23 := (h17.call h9).imp (((Built.sim_Deletion_correct.localize h8.plus).call h9).call ((h6.here).down h8))
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every h23))))
  decide

theorem Built.sim_Deletion_price : Built (@TreeColors.Deletion.price) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Deletion_supports.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Relative_cap : Built (@TreeColors.Relative.cap) (10000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h7 := (Built.sim_OwnCode_weave.localize h3.plus).call (h3.here)
    exact Live.close (h3.lam ((Built.sim_OwnCode_newRow.localize h3.plus).call h7))
  decide

theorem Built.sim_Relative_alongTree : Built (@TreeColors.Relative.alongTree) (100000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h5 := h2.arr ((Area.sim_Levels_Plan.localize (fun _ : Unit => digit 0)).arr h2)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h9 := h8.here
    let h10 := (h5.here).down h8
    let h15 := (Built.sim_OwnCode_newRow.localize h8.plus).call h9
    let h20 := (Area.nat.localize h8.plus).arr (Area.sim_Levels_Plan.localize h8.plus)
    let h21 := h20.here
    let h22 := h10.down h20
    let h23 := h9.down h20
    let h29 := Area.nat.localize h20.plus
    let h37 := h29.lam (((h22.down h29).call (h23.down h29)).call ((h21.down h29).call (h29.here)))
    let h38 := (Built.sim_Relative_cap.localize h20.plus).call h37
    let h40 := h20.every (((h22.call h23).call ((Built.sim_Levels_Plan_fan.localize h20.plus).call h21)).is h38)
    let h41 := h8.every h40
    let h43 := h5.lam ((h8.every (((h10.call h9).call (Built.sim_Levels_Plan_bud.localize h8.plus)).is h15)).and h41)
    refine Live.close (Live.solve h43 ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g p
      induction p with
      | bud => exact (a g).symm
      | fan c ih => rw [TreeColors.Relative.alongTree,b];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Relative.alongTree.eq_1,@TreeColors.Relative.alongTree.eq_2⟩
  decide

theorem Built.sim_Relative_listAll : Built (@TreeColors.Relative.listAll) (1000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := h2.arr (h1.arr h2)
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.here
    let h9 := (h4.here).down h7
    let h15 := Area.nat.localize h7.plus
    let h16 := h15.here
    let h18 := h8.down h15
    let h27 := (Built.sim_OwnCode_decode.localize h15.plus).call h16
    let h28 := ((Built.sim_Blueprints_plan.localize h15.plus).call h18).call h27
    let h29 := ((Built.sim_Relative_alongTree.localize h15.plus).call h18).call h28
    let h32 := h7.every (h15.every ((((h9.down h15).call h18).call (h16.succ)).is h29))
    refine Live.close (Live.solve (h4.lam ((h7.every (((h9.call h8).call (Live.nat 0 h7.plus)).is h8)).and h32)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Relative.listAll.eq_1,t0]
      | succ m ih => rw [TreeColors.Relative.listAll.eq_2,t1]
    rintro rfl
    exact ⟨@TreeColors.Relative.listAll.eq_1,@TreeColors.Relative.listAll.eq_2⟩
  decide

theorem Built.sim_Relative_full : Built (@TreeColors.Relative.full) (10000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := (Built.sim_Relative_listAll.localize h2.plus).call (h2.here)
    exact Live.close (h2.lam ((Built.sim_Relative_cap.localize h2.plus).call h6))
  decide

theorem Built.sim_Levels_source89 : Built (@TreeColors.Levels.source89) (1000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h12 := ((Built.sim_Levels_source88.localize h6.plus).call ((h3.here).down h6)).call (h6.here)
    exact Live.close (h3.lam (h6.lam ((Built.sim_Relative_full.localize h6.plus).call h12)))
  decide

theorem Built.sim_Levels_growth89 : Built (@TreeColors.Levels.growth89) (10000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source89.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_growth88.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_engine89 : Built (@TreeColors.Levels.engine89) (100000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine88.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_growth89.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control89 : Built (@TreeColors.Levels.control89) (1000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control88.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine89.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Deletion_run : Built (@TreeColors.Deletion.run) (10000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Deletion_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_OwnCode_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control89.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide
end
end Kinetic

/- KineticScript -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Scripts_meaning : Built (@TreeColors.Scripts.meaning) (10000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h6 := h3.arr ((Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr h3)
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h10 := h9.arr h9
    let h11 := h10.here
    let h12 := (h6.here).down h10
    let h13 := h12.call h11
    let h16 := Area.nat.localize h10.plus
    let h17 := h16.arr h16
    let h26 := Area.sim_Desk_Cmd.localize h10.plus
    let h27 := h26.here
    let h28 := h12.down h26
    let h29 := h11.down h26
    let h30 := h28.call h29
    let h34 := Area.nat.localize h26.plus
    let h35 := h34.arr h34
    let h36 := h35.here
    let h41 := h27.down h35
    let h42 := ((Built.sim_Blueprints_plan.localize h35.plus).call h36).call h41
    let h44 := h35.lam (((Built.sim_Relative_alongTree.localize h35.plus).call h36).call h42)
    let h47 := h10.every (h26.every ((h30.call ((Built.sim_Desk_Cmd_call.localize h26.plus).call h27)).is h44))
    let h48 := Area.sim_Desk_Cmd.localize h26.plus
    let h49 := h48.here
    let h50 := h28.down h48
    let h51 := h29.down h48
    let h54 := h27.down h48
    let h58 := Area.nat.localize h48.plus
    let h59 := h58.arr h58
    let h63 := (h50.down h59).call (h51.down h59)
    let h70 := h59.lam ((h63.call (h49.down h59)).call ((h63.call (h54.down h59)).call (h59.here)))
    let h71 := ((h50.call h51).call (((Built.sim_Desk_Cmd_seq.localize h48.plus).call h54).call h49)).is h70
    let h79 := Area.nat.localize h35.plus
    let h81 := Area.nat.localize h79.plus
    let h90 := (((h28.down h35).down h79).call ((h29.down h35).down h79)).call (h41.down h79)
    let h95 := h79.lam ((((Live.sim_repeatOp (h81.arr h81)).call h90).call (h79.here)).call (h36.down h79))
    let h97 := h35.lam ((Built.sim_Relative_cap.localize h35.plus).call h95)
    let h100 := h10.every (h26.every ((h30.call ((Built.sim_Desk_Cmd_loop.localize h26.plus).call h27)).is h97))
    let h103 := Live.no h26.plus
    let h111 := Live.no h48.plus
    let h114 := Area.sim_Desk_Cmd.localize h48.plus
    let h120 := ((Built.sim_Desk_Cmd_seq.localize h114.plus).call (h49.down h114)).call (h114.here)
    let h133 := (h30.call h27).is (h35.lam h36)
    let h134 := (h48.every ((h54.is ((Built.sim_Desk_Cmd_loop.localize h48.plus).call h49)).imp h111)).imp h133
    let h135 := (h48.every (h114.every (((h54.down h114).is h120).imp (Live.no h114.plus)))).imp h134
    let h136 := (h48.every ((h54.is ((Built.sim_Desk_Cmd_call.localize h48.plus).call h49)).imp h111)).imp h135
    let h137 := ((h27.is (Built.sim_Desk_Cmd_inc.localize h26.plus)).imp h103).imp h136
    let h140 := h10.every (h26.every (((h27.is (Built.sim_Desk_Cmd_ask.localize h26.plus)).imp h103).imp h137))
    let h143 := h47.and ((h10.every (h26.every (h48.every h71))).and (h100.and h140))
    let h144 := (h10.every ((h13.call (Built.sim_Desk_Cmd_inc.localize h10.plus)).is h11)).and h143
    let h145 := (h10.every ((h13.call (Built.sim_Desk_Cmd_ask.localize h10.plus)).is (h17.lam (h17.here)))).and h144
    refine Live.close (Live.solve (h6.lam h145) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b,c,d,e,q⟩
      funext H p
      induction p with
      | ask => exact (a H).symm
      | inc => exact (b H).symm
      | call x ih => exact (c H x).symm
      | seq x y ix iy => rw [TreeColors.Scripts.meaning,d,ix,iy]
      | loop x ix => rw [TreeColors.Scripts.meaning,e,ix]
      | _ => rw [TreeColors.Scripts.meaning,q] <;> first | rfl | intros; contradiction
    rintro rfl
    exact ⟨@TreeColors.Scripts.meaning.eq_1,@TreeColors.Scripts.meaning.eq_2,@TreeColors.Scripts.meaning.eq_3,
      @TreeColors.Scripts.meaning.eq_4,@TreeColors.Scripts.meaning.eq_5,@TreeColors.Scripts.meaning.eq_6⟩
  decide

theorem Built.sim_Scripts_menu : Built (@TreeColors.Scripts.menu) (100000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := (h2.arr h2).arr (h2.arr (h1.arr h2))
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h10 := h9.arr h9
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.arr h12
    let h14 := h13.here
    let h16 := ((h6.here).down h10).down h13
    let h17 := (h10.here).down h13
    let h25 := Area.nat.localize h13.plus
    let h26 := h25.here
    let h28 := h17.down h25
    let h30 := h14.down h25
    let h37 := (Built.sim_OwnCode_decode.localize h25.plus).call h26
    let h39 := (((Built.sim_Scripts_meaning.localize h25.plus).call h28).call h37).call h30
    let h43 := h10.every (h13.every (h25.every (((((h16.down h25).call h28).call h30).call (h26.succ)).is h39)))
    let h44 := (h10.every (h13.every ((((h16.call h17).call h14).call (Live.nat 0 h13.plus)).is h14))).and h43
    refine Live.close (Live.solve (h6.lam h44) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 m
      induction m with
      | zero => rw [TreeColors.Scripts.menu.eq_1,t0]
      | succ m ih => rw [TreeColors.Scripts.menu.eq_2,t1]
    rintro rfl
    exact ⟨@TreeColors.Scripts.menu.eq_1,@TreeColors.Scripts.menu.eq_2⟩
  decide

theorem Built.sim_Scripts_book : Built (@TreeColors.Scripts.book) (1000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h12 := ((Built.sim_Scripts_menu.localize h6.plus).call ((h3.here).down h6)).call (h6.here)
    exact Live.close (h3.lam (h6.lam ((Built.sim_Relative_cap.localize h6.plus).call h12)))
  decide

theorem Built.sim_Levels_source90 : Built (@TreeColors.Levels.source90) (100000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h14 := ((Built.sim_Levels_source89.localize h6.plus).call ((h3.here).down h6)).call (h6.here)
    let h15 := ((Built.sim_Scripts_book.localize h6.plus).call (Built.sim_Relative_full.localize h6.plus)).call h14
    exact Live.close (h3.lam (h6.lam h15))
  decide

theorem Built.sim_Levels_growth90 : Built (@TreeColors.Levels.growth90) (1000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source90.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_growth89.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_engine90 : Built (@TreeColors.Levels.engine90) (10000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine89.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_growth90.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control90 : Built (@TreeColors.Levels.control90) (100000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control89.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine90.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Scales_possible : Built (@TreeColors.Scales.possible) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h11 := ((Built.mul.localize h3.plus).call (Live.nat 2 h3.plus)).call ((h1.here).down h3)
    let h15 := (Built.upto.localize h3.plus).call (((Built.add.localize h3.plus).call h11).call (Live.nat 1 h3.plus))
    let h22 := h1.lam (h3.lam (h15.call (((Built.power.localize h3.plus).call (Live.nat 3 h3.plus)).call (h3.here))))
    refine Live.close (Live.congr h22 ?_)
    intro _
    funext a b
    exact propext TreeColors.Scales.sharp.symm
  decide

theorem Built.sim_Scales_enough : Built (@TreeColors.Scales.enough) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h23 := (h17.call h9).imp (((Built.sim_Scales_possible.localize h8.plus).call h9).call ((h6.here).down h8))
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every h23))))
  decide

theorem Built.sim_Scales_price : Built (@TreeColors.Scales.price) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Scales_enough.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Scales_run : Built (@TreeColors.Scales.run) (1000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Scales_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Deletion_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control90.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide
end
end Kinetic

/- KineticKinds -/
namespace TreeColors.Bracket
open TypesUp
noncomputable section

def presents (A : Type) (F : Nat → Operator) :=
  ∃ (E : Rate → A) (D : A → Rate) (ap : Nat → A → A → A)
    (bind : Nat → (A → A) → A) (norm : Nat → A → A)
    (un : Nat → (Nat → A) → A) (start : Nat → A) (dn : Nat → A → Operator),
    (∀ x, D (E x) = x) ∧
    (∀ x, D (norm 0 x) = D x) ∧
    (∀ k f x, ap k (norm (k+1) f) x = ap k f x) ∧
    (∀ k f x, ap k (bind k f) x = norm k (f (norm k x))) ∧
    (∀ g, un 0 g = E (Relative.cap (fun i => D (g i)))) ∧
    (∀ k g, un (k+1) g = bind k (fun x => un k (fun i => ap k (g i) x))) ∧
    start 0 = bind 1 (fun h => bind 0 (fun x =>
       E (Scripts.book (fun r => D (ap 0 h (E r))) (D x)))) ∧
    (∀ k, start (k+1) = bind (k+2) (fun h => bind (k+1) (fun x =>
       un (k+1) (fun i => repeatOp (ap (k+1) h) i x)))) ∧
    (∀ h r, dn 0 h r = D (ap 0 (ap 1 h (bind 0 (fun x => E (Relative.full (D x))))) (E r))) ∧
    (∀ k h, dn (k+1) h = dn k (ap (k+2) h (start k))) ∧
    (∀ k, F k = dn k (start k))

def matchAt {A : Type} (D : A → Rate) (ap : Nat → A → A → A) :
    (k : Nat) → A → TypesUp.Level k → Prop
  | 0 => fun y t => D y = t
  | k+1 => fun y t => ∀ x z, matchAt D ap k x z → matchAt D ap k (ap k y x) (t z)
set_option maxHeartbeats 1200000

theorem faithful {A F} (p : presents A F) : F = TypesUp.stage := by
  obtain ⟨E,D,ap,bd,norm,un,st,dn,de,dn0,an,ab,u0,us,s0,ss,b0,bs,spec⟩ := p
  let R := matchAt D ap
  have push {k} {x : A} {t : TypesUp.Level k} (r : R k x t) : R k (norm k x) t := by
    cases k with
    | zero => exact (dn0 _).trans r
    | succ k =>
      intro a b h
      rw [an]
      exact r a b h
  have liftMap {k} (g : A → A) (v : TypesUp.Level (k+1))
      (w : ∀ x z, R k x z → R k (g x) (v z)) : R (k+1) (bd k g) v := by
    intro x z r
    rw [ab]
    exact push (w _ _ (push r))
  have combine (k) (g : Nat → A) (v : Nat → TypesUp.Level k)
      (w : ∀ i, R k (g i) (v i)) : R k (un k g) (unite k v) := by
    induction k generalizing g with
    | zero =>
      rw [u0]
      exact (de _).trans (congrArg Relative.cap (funext w))
    | succ k ih =>
      rw [us]
      apply liftMap
      intro x z r
      exact ih _ (fun i => v i z) (fun i => w i x z r)
  have first (k) : R (k+2) (st k) (seed k) := by
    cases k with
    | zero =>
      rw [s0]
      apply liftMap
      intro h H q
      apply liftMap
      intro y t e
      have d : D y = t := e
      have b : (fun r => D (ap 0 h (E r))) = H := funext fun r => q (E r) r (de r)
      rw [d,b]
      exact de _
    | succ k =>
      rw [ss]
      apply liftMap
      intro h H q
      apply liftMap
      intro x z r
      apply combine (k+1) _ (fun i => repeatOp H i z)
      intro i
      induction i with
      | zero => exact r
      | succ i ih => exact q _ _ ih
  have last (k) (h : A) (H : TypesUp.Level (k+2)) (w : R (k+2) h H) : dn k h = lower k H := by
    induction k generalizing h with
    | zero =>
      have l : R 1 (bd 0 fun x => E (Relative.full (D x))) Relative.full := by
        apply liftMap
        intro x z r
        rw [show D x = z from r]
        exact de _
      funext r
      rw [b0]
      exact w _ _ l (E r) r (de r)
    | succ k ih =>
      rw [bs]
      exact ih _ _ (w _ _ (first k))
  funext k
  exact (spec k).trans (last k _ _ (first k))

abbrev Shelf := ∀ k, TypesUp.Level k

def initial : Shelf
  | 0 => fun _ => 0
  | _+1 => id

def put (k : Nat) (v : TypesUp.Level k) : Shelf :=
  fun j => if q : k = j then q ▸ v else initial j

theorem atPut (k) (v : TypesUp.Level k) : put k v k = v := by simp [put]

def useAt (k : Nat) (h x : Shelf) : Shelf := put k (h (k+1) (x k))

def build (k : Nat) (f : Shelf → Shelf) : Shelf := put (k+1) (fun x => f (put k x) k)

def normal (k : Nat) (x : Shelf) := put k (x k)

def merged : Nat → (Nat → Shelf) → Shelf
  | 0 => fun g => put 0 (Relative.cap (fun i => g i 0))
  | k+1 => fun g => build k (fun x => merged k (fun i => useAt k (g i) x))

def begun : Nat → Shelf
  | 0 => build 1 (fun h => build 0 (fun x =>
       put 0 (Scripts.book (fun r => useAt 0 h (put 0 r) 0) (x 0))))
  | k+1 => build (k+2) (fun h => build (k+1) (fun x =>
       merged (k+1) (fun i => repeatOp (useAt (k+1) h) i x)))

def ending : Nat → Shelf → Operator
  | 0 => fun h r => useAt 0 (useAt 1 h (build 0 (fun x => put 0 (Relative.full (x 0))))) (put 0 r) 0
  | k+1 => fun h => ending k (useAt (k+2) h (begun k))

theorem realized : ∃ F, presents Shelf F := by
  refine ⟨fun k => ending k (begun k),put 0,(fun x => x 0),useAt,build,normal,
    merged,begun,ending,atPut 0,fun _ => atPut _ _,?_,?_,fun _ => rfl,fun _ _ => rfl,
    rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  · intro k f x
    simp only [useAt,normal,atPut]
  intro k f x
  exact congrArg (fun z : TypesUp.Level (k+1) => put k (z (x k)))
    (atPut (k+1) (fun y => f (put k y) k))

theorem characterizes (F : Nat → Operator) :
    (∃ A : Type, presents A F) ↔ TypesUp.stage = F := by
  constructor
  · rintro ⟨A,p⟩
    exact (faithful p).symm
  rintro rfl
  obtain ⟨G,h⟩ := realized
  exact ⟨Shelf,(faithful h) ▸ h⟩
end
end TreeColors.Bracket

/- KineticModel -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_Bracket_presents {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Bracket.presents (A i)) (10000000000000000000000000000000000000000*u0 + 10000000000000000000000000000000000000000) := by
  apply Live.bump
  · let h1 := Area.nat.localize e
    let h2 := h1.arr h1
    let h4 := h1.arr (h2.arr h2)
    let h6 := Area.nat.localize h4.plus
    let h8 := zA.down h4
    let h9 := (h6.arr h6).arr h8
    let h11 := h8.down h9
    let h12 := Area.nat.localize h9.plus
    let h14 := h11.arr (h12.arr h12)
    let h17 := h11.down h14
    let h20 := (Area.nat.localize h14.plus).arr (h17.arr (h17.arr h17))
    let h23 := h17.down h20
    let h26 := (Area.nat.localize h20.plus).arr ((h23.arr h23).arr h23)
    let h29 := h23.down h26
    let h31 := (Area.nat.localize h26.plus).arr (h29.arr h29)
    let h33 := Area.nat.localize h31.plus
    let h34 := h29.down h31
    let h37 := h33.arr ((h33.arr h34).arr h34)
    let h40 := h34.down h37
    let h41 := (Area.nat.localize h37.plus).arr h40
    let h43 := Area.nat.localize h41.plus
    let h44 := h40.down h41
    let h45 := h43.arr h43
    let h48 := h43.arr (h44.arr (h45.arr h45))
    let h49 := h48.here
    let h50 := Area.nat.localize h48.plus
    let h51 := h50.arr h50
    let h52 := h51.here
    let h58 := ((((((h14.here).down h20).down h26).down h31).down h37).down h41).down h48
    let h66 := (((((((h9.here).down h14).down h20).down h26).down h31).down h37).down h41).down h48
    let h72 := h44.down h48
    let h73 := h72.here
    let h74 := h58.down h72
    let h77 := (((h31.here).down h37).down h41).down h48
    let h79 := Live.nat 0 h72.plus
    let h86 := h50.here
    let h87 := h72.down h50
    let h88 := h87.here
    let h89 := h87.down h87
    let h90 := h89.here
    let h95 := (((((h20.here).down h26).down h31).down h37).down h41).down h48
    let h96 := h95.down h50
    let h97 := h96.down h87
    let h98 := h97.down h89
    let h99 := h86.down h87
    let h100 := h99.down h89
    let h101 := h98.call h100
    let h102 := h77.down h50
    let h108 := ((Built.add.localize h89.plus).call h100).call (Live.nat 1 h89.plus)
    let h110 := h88.down h89
    let h115 := (h101.call h110).call h90
    let h117 := h89.every (((h101.call ((((h102.down h87).down h89).call h108).call h110)).call h90).is h115)
    let h120 := h87.arr h87
    let h122 := h87.down h120
    let h123 := h122.here
    let h127 := (h86.down h120).down h122
    let h132 := ((((h26.here).down h31).down h37).down h41).down h48
    let h133 := h132.down h50
    let h137 := (h120.here).down h122
    let h139 := (((h96.down h120).down h122).call h127).call ((((h133.down h120).down h122).call h127).call h137)
    let h143 := ((h102.down h120).down h122).call h127
    let h150 := h50.every (h120.every (h122.every ((h139.call h123).is (h143.call (h137.call (h143.call h123))))))
    let h151 := h50.arr h72
    let h152 := h151.here
    let h154 := ((h37.here).down h41).down h48
    let h161 := Area.nat.localize h151.plus
    let h168 := h161.lam (((h58.down h151).down h161).call ((h152.down h161).call (h161.here)))
    let h170 := (h66.down h151).call ((Built.sim_Relative_cap.localize h151.plus).call h168)
    let h174 := (Area.nat.localize h50.plus).arr h87
    let h175 := h174.here
    let h176 := h154.down h50
    let h177 := h176.down h174
    let h179 := h86.down h174
    let h184 := (h177.call (((Built.add.localize h174.plus).call h179).call (Live.nat 1 h174.plus))).call h175
    let h187 := h87.down h174
    let h190 := h179.down h187
    let h192 := Area.nat.localize h187.plus
    let h201 := ((h175.down h187).down h192).call (h192.here)
    let h203 := (h187.here).down h192
    let h205 := h192.lam ((((((h96.down h174).down h187).down h192).call (h190.down h192)).call h201).call h203)
    let h209 := h184.is (((h133.down h174).call h179).call (h187.lam (((h177.down h187).call h190).call h205)))
    let h212 := (h41.here).down h48
    let h217 := h132.down h72
    let h219 := h72.down h72
    let h221 := h66.down h72
    let h222 := h221.down h219
    let h224 := Area.nat.localize h219.plus
    let h225 := h224.arr h224
    let h227 := h74.down h219
    let h229 := h95.down h72
    let h236 := (((h229.down h219).down h225).call (Live.nat 0 h225.plus)).call ((h73.down h219).down h225)
    let h241 := h225.lam ((h227.down h225).call (h236.call ((h222.down h225).call (h225.here))))
    let h245 := h222.call (((Built.sim_Scripts_book.localize h219.plus).call h241).call (h227.call (h219.here)))
    let h249 := (h132.call (Live.nat 1 h48.plus)).call (h72.lam ((h217.call h79).call (h219.lam h245)))
    let h251 := h212.down h50
    let h253 := (Built.add.localize h50.plus).call h86
    let h262 := (Built.add.localize h87.plus).call h99
    let h264 := h262.call (Live.nat 1 h87.plus)
    let h269 := Area.nat.localize h89.plus
    let h279 := ((Built.add.localize h269.plus).call (h100.down h269)).call (Live.nat 1 h269.plus)
    let h282 := ((h98.down h269).call h279).call (h110.down h269)
    let h286 := (((Live.sim_repeatOp ((h89.down h89).down h269)).call h282).call (h269.here)).call (h90.down h269)
    let h289 := h89.lam ((((h176.down h87).down h89).call h108).call (h269.lam h286))
    let h292 := (h133.call (h253.call (Live.nat 2 h50.plus))).call (h87.lam (((h133.down h87).call h264).call h289))
    let h295 := Area.nat.localize h72.plus
    let h296 := h295.arr h295
    let h297 := h296.here
    let h300 := Live.nat 0 h296.plus
    let h302 := h73.down h296
    let h305 := h74.down h296
    let h306 := h229.down h296
    let h313 := h219.down h296
    let h315 := h221.down h296
    let h320 := (Built.sim_Relative_full.localize h313.plus).call ((h305.down h313).call (h313.here))
    let h323 := ((h217.down h296).call h300).call (h313.lam ((h315.down h313).call h320))
    let h326 := h315.call h297
    let h327 := ((h306.call h300).call (((h306.call (Live.nat 1 h296.plus)).call h302).call h323)).call h326
    let h330 := h296.every ((((((h49.down h72).down h296).call h300).call h302).call h297).is (h305.call h327))
    let h332 := h49.down h50
    let h333 := h332.down h87
    let h343 := ((h97.call (h262.call (Live.nat 2 h87.plus))).call h88).call ((h251.down h87).call h99)
    let h355 := ((((((((h4.here).down h9).down h14).down h20).down h26).down h31).down h37).down h41).down h48
    let h362 := h50.every (((h355.down h50).call h86).is ((h332.call h86).call (h251.call h86)))
    let h363 := (h50.every (h87.every (((h333.call h264).call h88).is ((h333.call h99).call h343)))).and h362
    let h365 := (h50.every ((h251.call (h253.call (Live.nat 1 h50.plus))).is h292)).and ((h72.every h330).and h363)
    let h367 := (h50.every (h174.every h209)).and (((h212.call (Live.nat 0 h48.plus)).is h249).and h365)
    let h369 := h150.and ((h151.every ((((h154.down h151).call (Live.nat 0 h151.plus)).call h152).is h170)).and h367)
    let h370 := (h50.every (h87.every h117)).and h369
    let h371 := (h72.every ((h74.call (((h77.down h72).call h79).call h73)).is (h74.call h73))).and h370
    let h374 := h41.any (h48.any ((h51.every (((h58.down h51).call ((h66.down h51).call h52)).is h52)).and h371))
    exact (h4.lam (h9.any (h14.any (h20.any (h26.any (h31.any (h37.any h374)))))))
  omega
end
end Kinetic

/- KineticPackage -/
namespace TreeColors.Bracket
noncomputable section

def insert (f : Rate) (g : Nat → Rate) : Nat → Rate
  | 0 => f
  | n+1 => g n
end
end TreeColors.Bracket

/- KineticMeters -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Bracket_insert : Built (@TreeColors.Bracket.insert) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h1.arr h2
    let h5 := h2.arr (h3.arr h3)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h10 := Area.nat.localize h8.plus
    let h12 := h10.arr (h10.arr h10)
    let h13 := h12.here
    let h15 := ((h5.here).down h8).down h12
    let h16 := (h8.here).down h12
    let h24 := Area.nat.localize h12.plus
    let h25 := h24.here
    let h29 := h13.down h24
    let h35 := h24.every (((((h15.down h24).call (h16.down h24)).call h29).call (h25.succ)).is (h29.call h25))
    let h37 := h8.every (h12.every h35)
    let h39 := h5.lam ((h8.every (h12.every ((((h15.call h16).call h13).call (Live.nat 0 h12.plus)).is h16))).and h37)
    refine Live.close (Live.solve h39 ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 m
      induction m with
      | zero => rw [TreeColors.Bracket.insert.eq_1,t0]
      | succ m ih => rw [TreeColors.Bracket.insert.eq_2,t1]
    rintro rfl
    exact ⟨@TreeColors.Bracket.insert.eq_1,@TreeColors.Bracket.insert.eq_2⟩
  decide

theorem Built.sim_Levels_gather : Built (@TreeColors.Levels.gather) (100000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h9 := h6.arr (h7.arr h7)
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.arr h11
    let h13 := h12.arr h12
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.arr h15
    let h17 := h16.here
    let h21 := Area.nat.localize h16.plus
    let h34 := h17.down h21
    let h35 := ((((((h4.here).down h9).down h13).down h16).down h21).call (((h13.here).down h16).down h21)).call h34
    let h37 := h21.lam ((((((h9.here).down h13).down h16).down h21).call (h21.here)).call h35)
    let h38 := ((Built.sim_Bracket_insert.localize h16.plus).call h17).call h37
    refine Live.close (Live.congr (h4.lam (h9.lam (h13.lam (h16.lam ((Built.sim_Relative_cap.localize h16.plus).call h38))))) ?_)
    intro _
    funext V F U f
    unfold TreeColors.Levels.gather
    apply congrArg TreeColors.Relative.cap
    funext n
    cases n <;> rfl
  decide

theorem Built.sim_Parcels_enough : Built (@TreeColors.Parcels.enough) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Spectrum.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h21 := Live.nat 2 h8.plus
    let h26 := ((Built.mul.localize h8.plus).call h21).call (((Built.power.localize h8.plus).call h21).call h9)
    let h32 := ((Built.add.localize h8.plus).call ((h6.here).down h8)).call (Live.nat 1 h8.plus)
    let h37 := h4.lam (h6.lam (h8.every ((h17.call h9).imp (((Built.upto.localize h8.plus).call h26).call h32))))
    refine Live.close (Live.congr (h2.lam h37) ?_)
    intro _
    funext f n b
    apply propext
    exact ⟨fun h k p => (TreeColors.Parcels.sharp k b).mpr (h k p),
      fun h k p => (TreeColors.Parcels.sharp k b).mp (h k p)⟩
  decide

theorem Built.sim_Parcels_price : Built (@TreeColors.Parcels.price) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Parcels_enough.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_arrows : Built (@TreeColors.arrows) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr (h1.arr (h1.arr h1))
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h8 := (h4.here).down h6
    let h12 := Area.nat.localize h6.plus
    let h13 := h12.here
    let h15 := h7.down h12
    let h18 := h12.lam (((Built.mul.localize h12.plus).call h15).call h13)
    let h21 := h8.down h12
    let h25 := Area.nat.localize h12.plus
    let h33 := ((h21.down h25).call (h15.down h25)).call (h13.down h25)
    let h36 := Live.nat 1 h25.plus
    let h38 := h25.lam ((((Live.sim_repeatOp (Area.nat.localize h25.plus)).call h33).call (h25.here)).call h36)
    let h41 := h6.every (h12.every (((h21.call h15).call (h13.succ)).is h38))
    refine Live.close (Live.solve (h4.lam ((h6.every (((h8.call h7).call (Live.nat 0 h6.plus)).is h18)).and h41)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.arrows.eq_1,t0];rfl
      | succ m ih => rw [TreeColors.arrows.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.arrows.eq_1,@TreeColors.arrows.eq_2⟩
  decide

theorem Built.sim_PlotScale_unit : Built (@TreeColors.PlotScale.unit) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h8 := ((Built.sub.localize h1.plus).call h2).call (Live.nat 2 h1.plus)
    exact Live.close (h1.lam ((((Built.sim_arrows.localize h1.plus).call h2).call h8).call h2))
  decide

theorem Built.sim_ArrowRows_F : Built (@TreeColors.ArrowRows.F) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h6 := (Live.sim_repeatOp (Area.nat.localize h1.plus)).call (Built.sim_PlotScale_unit.localize h1.plus)
    exact Live.close (h1.lam ((h6.call h2).call h2))
  decide

theorem Built.sim_ArrowRows_Q : Built (@TreeColors.ArrowRows.Q) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := Built.sim_PlotScale_unit.localize h1.plus
    exact Live.close (h1.lam ((((Live.sim_repeatOp (Area.nat.localize h1.plus)).call h5).call (h5.call h2)).call h2))
  decide

theorem Built.sim_ArrowRows_Z : Built (@TreeColors.ArrowRows.Z) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h10 := ((Built.add.localize h1.plus).call h2).call (Live.nat 1 h1.plus)
    let h11 := ((Live.sim_repeatOp (Area.nat.localize h1.plus)).call (Built.sim_ArrowRows_Q.localize h1.plus)).call h10
    exact Live.close (h1.lam (h11.call h2))
  decide

theorem Built.sim_ArrowRows_Y : Built (@TreeColors.ArrowRows.Y) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h7 := ((Live.sim_repeatOp (Area.nat.localize h1.plus)).call (Built.sim_ArrowRows_F.localize h1.plus)).call h2
    exact Live.close (h1.lam (h7.call ((Built.sim_ArrowRows_Z.localize h1.plus).call h2)))
  decide

theorem Built.sim_ArrowRows_step : Built (@TreeColors.ArrowRows.step) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h9 := (Live.sim_repeatOp (Area.nat.localize h4.plus)).call (Built.sim_PlotScale_unit.localize h4.plus)
    exact Live.close (h2.lam (h4.lam ((h9.call (((h2.here).down h4).call h5)).call h5)))
  decide

theorem Built.sim_Altitude_tier : Built (@TreeColors.Altitude.tier) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := h2.arr (h1.arr h2)
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.here
    let h9 := (h4.here).down h7
    let h15 := Area.nat.localize h7.plus
    let h16 := h15.here
    let h17 := h9.down h15
    let h18 := h8.down h15
    let h22 := Area.nat.localize h15.plus
    let h23 := h22.here
    let h30 := ((h17.down h22).call (h18.down h22)).call (h16.down h22)
    let h34 := h22.lam ((((Live.sim_repeatOp (Area.nat.localize h22.plus)).call h30).call h23).call h23)
    let h37 := h7.every (h15.every (((h17.call h18).call (h16.succ)).is h34))
    refine Live.close (Live.solve (h4.lam ((h7.every (((h9.call h8).call (Live.nat 0 h7.plus)).is h8)).and h37)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Altitude.tier.eq_1,t0]
      | succ m ih => rw [TreeColors.Altitude.tier.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Altitude.tier.eq_1,@TreeColors.Altitude.tier.eq_2⟩
  decide

theorem Built.sim_Altitude_scale : Built (@TreeColors.Altitude.scale) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h9 := Area.nat.localize h3.plus
    let h10 := h9.here
    let h11 := h4.down h9
    let h14 := Area.nat.localize h9.plus
    let h15 := h14.here
    let h24 := ((Built.div.localize h14.plus).call h15).call (Live.nat 8 h14.plus)
    let h25 := ((Built.sim_Altitude_tier.localize h14.plus).call ((h11.down h14).call (h10.down h14))).call h24
    let h29 := h9.every ((h11.call (h10.succ)).is (h14.lam (h25.call h15)))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is (Built.sim_ArrowRows_Y.localize h3.plus)).and h29)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Altitude.scale.eq_1,t0]
      | succ m ih => rw [TreeColors.Altitude.scale.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Altitude.scale.eq_1,@TreeColors.Altitude.scale.eq_2⟩
  decide

theorem Built.sim_Summit_count : Built (@TreeColors.Summit.count) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h11 := h4.lam (((Built.sim_Altitude_scale.localize h4.plus).call (((h2.here).down h4).call h5)).call h5)
    exact Live.close (h2.lam h11)
  decide
end
end Kinetic

/- KineticComplete -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem Built.sim_TypesUp_stage : Built TreeColors.TypesUp.stage (10^43) := by
  let e := fun _ : Unit => digit 0
  let T := Nat → TreeColors.Operator
  let v := consE e T
  let A := fun j : PSigma (fun _ : PSigma (fun _ : Unit => T) => Type) => j.2
  letI za : ∀ i, Code (A i) := fun i => asToken (A i)
  have x : Zone (consE v Type) A 2 := Trace.cells (A:=A) (Trace.var v (fun _ => Type))
  let t := (Routed.var e T).wk Type
  have a := Routed.any (e:=v) (α:=Type) Area.type ((Live.sim_Bracket_presents x).call t.live).routed
  let r := Area.nat.arr Area.nat
  have b := Routed.lam (e:=e) (α:=T) (Area.nat.arr (r.arr r)) a
  exact Built.grow (Built.solve (P:=fun f : T => ∃ A, TreeColors.Bracket.presents A f)
    b TreeColors.Bracket.characterizes) (by decide)

theorem Built.sim_Levels_source91 : Built (@TreeColors.Levels.source91) (100000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source90.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_TypesUp_stage.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_gather.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_growth91 : Built (@TreeColors.Levels.growth91) (1000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source91.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_growth90.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_engine91 : Built (@TreeColors.Levels.engine91) (10000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine90.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_growth91.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control91 : Built (@TreeColors.Levels.control91) (100000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control90.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine91.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Parcels_run : Built (@TreeColors.Parcels.run) (1000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Parcels_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Scales_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control91.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide
end
end Kinetic

/- KineticArrow -/
namespace TreeColors
noncomputable section
namespace Summit
open Altitude ArrowRows

/-- Convert the previous complete arrow row into an index of the scale. -/
def rank92 (x : Nat) := scale (2 ^ step (count rank91) x) x

theorem row92 : shadows (count rank92) (count (fun n => scale (2^Parcels.run n) n)) := by
  intro x n w
  have h := Nat.le_trans w.1 w.2
  have j := (transfer floor91 w).2
  have z : rank92 x ≤ scale (2^Parcels.run n) n := Nat.le_trans
    (shadowsAt _ w) (ordered h (Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_lt j)))
  exact Nat.le_trans (shadowsAt _ w) (ordered h z)
end Summit
end
end TreeColors

/- KineticVictory -/
namespace TreeColors
noncomputable section
open ArrowRows
namespace Fresh
open PlotScale Summit

theorem single {r : Rate} {b c} (w : 256 ≤ b) (t : step (count r) b < c) :
    unit b < c := by
  have v := (Altitude.regular (r b)).1 b (by omega)
  exact Nat.lt_of_le_of_lt (reps ⟨w,Nat.le_refl _⟩ (by
    change 1 ≤ Altitude.scale (r b) b
    omega)) t
end Fresh

theorem ninetySecondConfigurations (l) :
    (Kinetic.arrangements l).Nodup ∧ (Kinetic.arrangements l).length = Kinetic.total l :=
  ⟨Kinetic.distinct l,Kinetic.exactCount l⟩

theorem ninetySecondLarge : 256 ≤ ninetySecondEntry := by
  have a : 8 < Kinetic.pulse 1 := Kinetic.minimumStates Kinetic.starts
  have b : 2^8 ≤ Kinetic.pulse 2 := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt a))
    (Nat.le_of_lt (Kinetic.gain 1))
  exact Nat.le_trans b (Kinetic.charged (by decide : 2 ≤ 64))
end
end TreeColors
