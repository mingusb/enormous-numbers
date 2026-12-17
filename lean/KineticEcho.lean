import KineticLineGraph

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


theorem Built.sim_Lattice_radius : Built (@TreeColors.Lattice.radius) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Built.power.localize h1.plus).call (Live.nat 2 h1.plus)
    refine Live.close (Live.congr (h1.lam (h5.call (h5.call (h1.here)))) ?_)
    intro _;funext x;exact (TreeColors.Lattice.sharp x).symm
  decide

theorem Built.sim_Lattice_grid : Built (@TreeColors.Lattice.grid) (1000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Built.sim_Shifts_width.localize h1.plus).call (h1.here)
    exact Live.close (h1.lam ((Built.sim_Lattice_radius.localize h1.plus).call h5))
  decide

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

theorem Built.sim_ChorusCode_room : Built (@TreeColors.ChorusCode.room) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := (Built.sim_Echo_result.localize h1.plus).call (h1.here)
    refine Live.close (Live.congr (h1.lam (((Built.power.localize h1.plus).call (Live.nat 2 h1.plus)).call h7)) ?_)
    intro _;funext x;exact (TreeColors.ChorusCode.sharp _).symm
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

theorem Built.sim_seventyFourthEntry : Built (@TreeColors.seventyFourthEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventyThirdEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Lattice_grid.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_seventyFifthEntry : Built (@TreeColors.seventyFifthEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventyFourthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Echo_result.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_seventySixthEntry : Built (@TreeColors.seventySixthEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventyFifthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_ChorusCode_room.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_seventySeventhEntry : Built (@TreeColors.seventySeventhEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventySixthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_CircuitTowers_moves.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 736 in
theorem victory77 : 2^TreeColors.seventySeventhEntry < capacitor :=
  affordable Built.sim_seventySeventhEntry (q:=368) (by decide) (by decide)

end
end Kinetic
