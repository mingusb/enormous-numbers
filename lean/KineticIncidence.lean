import KineticBids

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Incidence_Vertex

def encode : TreeColors.Incidence.Vertex → Signal
  | .port x0 => pair (digit 0) (pair (send x0) (digit 0))
  | .copy x0 x1 => pair (digit 1) (pair (send x0) (pair (send x1) (digit 0)))

theorem unstamp {lft rgt : TreeColors.Incidence.Vertex} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | port x0 =>
    cases rgt with
    | port x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | copy x0 x1 =>
    cases rgt with
    | copy x0b x1b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := Code.exact (pairEq.mp q).1
      rw [h0, h1]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Incidence.Vertex := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0, has (field Nat) x0 → has w (pair (digit 0) (pair x0 (digit 0)))) ∧
  (∀ x0 x1, has (field Nat) x0 → has (field Nat) x1 → has w (pair (digit 1) (pair x0 (pair x1 (digit 0)))))

theorem correct : stable (field TreeColors.Incidence.Vertex) := by
  refine ⟨?_,?_⟩
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (TreeColors.Incidence.Vertex.port x0b)
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=Nat) h1
    exact sent (TreeColors.Incidence.Vertex.copy x0b x1b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Incidence.Vertex, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | port x0 => exact p0 _ (sent x0)
  | copy x0 x1 => exact p1 _ _ (sent x0) (sent x1)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h2 := (Trace.source (fun s : Signal => s)).relay
    let h3 := Trace.input (fun s : Signal => s)
    let h5 := h3.pair (Trace.zero (extend (fun s : Signal => s)))
    let h8 := (Area.nat.trace (extend (fun s : Signal => s))).inside h3
    let h12 := h3.relay
    let h13 := Trace.input (extend (fun s : Signal => s))
    let h16 := h12.pair (h13.pair (Trace.zero (extend (extend (fun s : Signal => s)))))
    let h19 := (Area.nat.trace (extend (extend (fun s : Signal => s)))).inside h13
    let h20 := h19.ifThen ((h2.relay).inside ((Trace.digit 1 (extend (extend (fun s : Signal => s)))).pair h16))
    let h23 := (((Area.nat.trace (extend (extend (fun s : Signal => s)))).inside h12).ifThen h20).forallWire
    let h24 := h23.forallWire
    let h25 := ((h8.ifThen (h2.inside ((Trace.digit 0 (extend (fun s : Signal => s))).pair h5))).forallWire).both h24
    exact h25
  decide

end Paint_Incidence_Vertex

theorem Area.sim_Incidence_Vertex : Area TreeColors.Incidence.Vertex 20000 :=
  Area.closure Paint_Incidence_Vertex.correct Paint_Incidence_Vertex.covered Paint_Incidence_Vertex.check

theorem Built.sim_Incidence_Vertex_port : Built TreeColors.Incidence.Vertex.port 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 0 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Incidence_Vertex_copy : Built TreeColors.Incidence.Vertex.copy 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    exact (Trace.digit 1 _).pair (((Routed.var _ Nat).wk Nat).trace.pair ((Routed.var _ Nat).trace.pair (Trace.zero _)))
  decide

theorem validCopy {n a k : Nat} {v : TreeColors.Incidence.Board n} :
    TreeColors.Incidence.allowed v (.copy a k) =
      (∃ i : Fin (2^n), i.val = a ∧ k < v i) := by
  rw [TreeColors.Incidence.allowed]
  exact propext ⟨fun ⟨h,p⟩ => ⟨⟨_,h⟩,rfl,p⟩,fun ⟨i,e,p⟩ => by subst a;exact ⟨i.isLt,p⟩⟩

theorem Built.sim_Incidence_allowed : Built (@TreeColors.Incidence.allowed) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h8 := Area.nat.localize h1.plus
    let h12 := (Area.sim_Incidence_Vertex.localize h1.plus).arr (Area.prop.localize h1.plus)
    let h13 := (((((Built.power.localize h1.plus).call (Live.nat 2 h1.plus)).call (h1.here)).bounded).arr h8).arr h12
    let h14 := h1.pi h13
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.here
    let h23 := Area.nat.localize h16.plus
    let h24 := ((((Built.power.localize h16.plus).call (Live.nat 2 h16.plus)).call h17).bounded).arr h23
    let h26 := Area.nat.localize h24.plus
    let h27 := h26.here
    let h30 := (((h14.here).down h16).down h24).down h26
    let h32 := (h17.down h24).down h26
    let h34 := (h24.here).down h26
    let h41 := ((Built.less.localize h26.plus).call h27).call h32
    let h42 := (((h30.call h32).call h34).call ((Built.sim_Incidence_Vertex_port.localize h26.plus).call h27)).is h41
    let h46 := Area.nat.localize h26.plus
    let h47 := h46.here
    let h49 := h32.down h46
    let h51 := h34.down h46
    let h54 := h27.down h46
    let h56 := ((Built.sim_Incidence_Vertex_copy.localize h46.plus).call h54).call h47
    let h62 := (((Built.power.localize h46.plus).call (Live.nat 2 h46.plus)).call h49).bounded
    let h63 := h62.here
    let h72 := ((Built.less.localize h62.plus).call (h47.down h62)).call ((h51.down h62).call h63)
    let h75 := ((((h30.down h46).call h49).call h51).call h56).is (h62.any (((h63.finval).is (h54.down h62)).and h72))
    let h80 := (h16.every (h24.every (h26.every h42))).and (h16.every (h24.every (h26.every (h46.every h75))))
    refine Live.close (Live.solve (h14.lam h80) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨p,q⟩
      funext d v x
      cases x with
      | port i => exact (p d v i).symm
      | copy a k => exact validCopy.trans (q d v a k).symm
    rintro rfl
    exact ⟨fun _ _ _ => rfl,fun _ _ _ _ => validCopy⟩
  decide

theorem Built.sim_Incidence_link : Built (@TreeColors.Incidence.link) (100000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Incidence_Vertex.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))
    let h5 := h4.here
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h14 := ((h5.down h6).down h8).down h10
    let h15 := Built.sim_Incidence_Vertex_port.localize h10.plus
    let h17 := ((h6.here).down h8).down h10
    let h20 := Built.sim_Incidence_Vertex_copy.localize h10.plus
    let h21 := (h8.here).down h10
    let h25 := Built.testBit.localize h10.plus
    let h28 := Built.b1.localize h10.plus
    let h30 := ((h14.call (h15.call h17)).call ((h20.call h21).call h11)).is (((h25.call h21).call h17).is h28)
    let h42 := ((h14.call ((h20.call h17).call h21)).call (h15.call h11)).is (((h25.call h17).call h11).is h28)
    let h46 := Area.sim_Incidence_Vertex.localize h4.plus
    let h48 := Area.sim_Incidence_Vertex.localize h46.plus
    let h49 := h48.here
    let h50 := Area.nat.localize h48.plus
    let h52 := Area.nat.localize h50.plus
    let h54 := Area.nat.localize h52.plus
    let h55 := h54.here
    let h56 := (h46.here).down h48
    let h59 := ((h56.down h50).down h52).down h54
    let h60 := Built.sim_Incidence_Vertex_port.localize h54.plus
    let h62 := ((h50.here).down h52).down h54
    let h67 := ((h49.down h50).down h52).down h54
    let h68 := Built.sim_Incidence_Vertex_copy.localize h54.plus
    let h69 := (h52.here).down h54
    let h73 := Live.no h54.plus
    let h77 := h52.every (h54.every ((h59.is (h60.call h62)).imp ((h67.is ((h68.call h69).call h55)).imp h73)))
    let h87 := h52.every (h54.every ((h59.is ((h68.call h62).call h69)).imp ((h67.is (h60.call h55)).imp h73)))
    let h95 := (h50.every h87).imp (((((h5.down h46).down h48).call h56).call h49).is (Live.no h48.plus))
    let h99 := (h6.every (h8.every (h10.every h42))).and (h46.every (h48.every ((h50.every h77).imp h95)))
    refine Live.close (Live.solve (h4.lam ((h6.every (h8.every (h10.every h30))).and h99)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨p,q,r⟩
      funext x y
      cases x <;> cases y
      · symm;apply r <;> intros <;> contradiction
      · exact (p _ _ _).symm
      · exact (q _ _ _).symm
      · symm;apply r <;> intros <;> contradiction
    rintro rfl
    exact ⟨@TreeColors.Incidence.link.eq_1,@TreeColors.Incidence.link.eq_2,@TreeColors.Incidence.link.eq_3⟩
  decide

theorem Built.sim_Incidence_Match : Built (@TreeColors.Incidence.Match) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h8 := Area.nat.localize h1.plus
    let h9 := ((((Built.power.localize h1.plus).call (Live.nat 2 h1.plus)).call h2).bounded).arr h8
    let h14 := h2.down h9
    let h17 := Area.nat.localize h9.plus
    let h18 := ((((Built.power.localize h9.plus).call (Live.nat 2 h9.plus)).call h14).bounded).arr h17
    let h20 := Area.sim_Incidence_Vertex.localize h18.plus
    let h21 := h20.arr h20
    let h23 := Area.prop.localize h21.plus
    let h24 := h23.here
    let h25 := Area.sim_Incidence_Vertex.localize h23.plus
    let h26 := h25.here
    let h31 := (((h14.down h18).down h21).down h23).down h25
    let h32 := (Built.sim_Incidence_allowed.localize h25.plus).call h31
    let h36 := ((((h9.here).down h18).down h21).down h23).down h25
    let h44 := ((h21.here).down h23).down h25
    let h46 := (h32.call ((((h18.here).down h21).down h23).down h25)).call (h44.call h26)
    let h49 := Area.sim_Incidence_Vertex.localize h25.plus
    let h50 := h49.here
    let h55 := ((Built.sim_Incidence_allowed.localize h49.plus).call (h31.down h49)).call (h36.down h49)
    let h56 := h26.down h49
    let h57 := h55.call h56
    let h58 := h55.call h50
    let h59 := h44.down h49
    let h60 := h59.call h56
    let h61 := h59.call h50
    let h69 := Built.sim_Incidence_link.localize h49.plus
    let h78 := h25.every (h49.every (h57.imp (h58.imp (((h69.call h56).call h50).iff ((h69.call h60).call h61)))))
    let h80 := (h25.every (h49.every (h57.imp (h58.imp ((h60.is h61).imp (h56.is h50)))))).imp (h78.imp h24)
    let h85 := h18.lam (h21.lam (h23.every (((h25.every (((h32.call h36).call h26).imp h46)).imp h80).imp h24)))
    refine Live.close (Live.congr (h1.lam (h9.lam h85)) ?_)
    intro _
    funext b0 b1 b2 b3
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Incidence.Match b0 b1 b2 b3) (@TreeColors.Incidence.Match.mk b0 b1 b2 b3)
    intro m r h0
    induction m with
    | @mk x0 x1 x2 => exact h0 x0 x1 x2
  decide

theorem Built.sim_Incidence_embeds : Built (@TreeColors.Incidence.embeds) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h8 := Area.nat.localize h1.plus
    let h9 := ((((Built.power.localize h1.plus).call (Live.nat 2 h1.plus)).call h2).bounded).arr h8
    let h14 := h2.down h9
    let h17 := Area.nat.localize h9.plus
    let h18 := ((((Built.power.localize h9.plus).call (Live.nat 2 h9.plus)).call h14).bounded).arr h17
    let h20 := Area.sim_Incidence_Vertex.localize h18.plus
    let h21 := h20.arr h20
    let h28 := ((h9.here).down h18).down h21
    let h30 := (h18.here).down h21
    let h31 := (((Built.sim_Incidence_Match.localize h21.plus).call ((h14.down h18).down h21)).call h28).call h30
    exact Live.close (h1.lam (h9.lam (h18.lam (h21.any (h31.call (h21.here))))))
  decide

theorem Built.sim_Incidence_size : Built (@TreeColors.Incidence.size) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h4 := Live.nat 2 h1.plus
    let h8 := ((Built.add.localize h1.plus).call h2).call h4
    let h11 := Area.nat.localize h1.plus
    let h15 := (Built.sim_Incidence_embeds.localize h1.plus).call h8
    let h16 := (Live.sim_record (((((Built.power.localize h1.plus).call h4).call h8).bounded).arr h11)).call h15
    let h20 := Live.nat 2 h11.plus
    let h22 := Built.add.localize h11.plus
    let h25 := (h22.call (h2.down h11)).call h20
    let h27 := (Built.sim_Vectors_Box.localize h11.plus).call (((Built.power.localize h11.plus).call h20).call h25)
    let h34 := h11.lam (h27.call ((h22.call (((Built.mul.localize h11.plus).call h20).call h25)).call (h11.here)))
    exact Live.close (h1.lam (h16.call h34))
  decide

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

theorem Built.sim_Beacons_total : Built (@TreeColors.Beacons.total) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h7 := h6.here
    let h8 := (h3.here).down h6
    let h16 := Area.nat.localize h6.plus
    let h17 := h16.here
    let h19 := h7.down h16
    let h20 := (h8.down h16).call h19
    let h23 := Built.add.localize h16.plus
    let h30 := (h23.call (h20.call h17)).call (h19.call ((h23.call h17).call (Live.nat 2 h16.plus)))
    let h33 := h6.every (h16.every ((h20.call (h17.succ)).is h30))
    let h34 := (h6.every (((h8.call h7).call (Live.nat 0 h6.plus)).is (h7.call (Live.nat 1 h6.plus)))).and h33
    refine Live.close (Live.solve (h3.lam h34) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Beacons.total.eq_1,t0]
      | succ m ih => rw [TreeColors.Beacons.total.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Beacons.total.eq_1,@TreeColors.Beacons.total.eq_2⟩
  decide

theorem Built.sim_Beacons_fires : Built (@TreeColors.Beacons.fires) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h13 := ((h3.here).down h6).down h8
    let h15 := (Built.sim_Machine_Eval.localize h8.plus).call ((Built.sim_Scan_Box_p.localize h8.plus).call h13)
    let h21 := (((h1.here).down h3).down h6).down h8
    let h23 := Live.nat 0 h8.plus
    let h26 := ((((h15.call ((Built.sim_Scan_Box_e.localize h8.plus).call h13)).call h21).call h23).call h23).call h9
    let h27 := Area.nat.localize h8.plus
    let h31 := h13.down h27
    let h33 := (Built.sim_Machine_Eval.localize h27.plus).call ((Built.sim_Scan_Box_q.localize h27.plus).call h31)
    let h41 := ((h6.here).down h8).down h27
    let h43 := ((Built.sim_Beacons_total.localize h27.plus).call h41).call (h27.here)
    let h45 := Live.nat 0 h27.plus
    let h46 := h41.call h45
    let h47 := (((h33.call ((Built.sim_Scan_Box_d.localize h27.plus).call h31)).call (h9.down h27)).call h43).call h46
    exact Live.close (h1.lam (h3.lam (h6.lam (h8.any (h26.and (h27.any (h47.call h45)))))))
  decide

theorem Built.sim_Beacons_steady : Built (@TreeColors.Beacons.steady) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.arr h3
    let h5 := h4.here
    let h8 := Area.sim_Scan_Box.localize h4.plus
    let h9 := h8.here
    let h12 := ((h1.here).down h4).down h8
    let h18 := ((Built.sim_Beacons_fires.localize h8.plus).call h12).call h9
    let h21 := ((Built.sim_OpenSet_same.localize h8.plus).call h18).call (h5.down h8)
    let h23 := h8.every ((((Built.sim_Scan_Size.localize h8.plus).call h12).call h9).imp h21)
    exact Live.close (h1.lam (h4.lam (((Built.sim_Increases.localize h4.plus).call h5).and h23)))
  decide

theorem Built.sim_Beacons_start : Built (@TreeColors.Beacons.start) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.arr h6
    let h8 := h7.here
    let h11 := ((h1.here).down h4).down h7
    let h16 := (h8.call h11).is ((h4.here).down h7)
    let h19 := h4.lam (h7.any ((((Built.sim_Beacons_steady.localize h7.plus).call h11).call h8).and h16))
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call h19))
  decide

theorem Built.sim_fiftyNinthEntry : Built (@TreeColors.fiftyNinthEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftyEighthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Incidence_size.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_sixtiethEntry : Built (@TreeColors.sixtiethEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftyNinthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Beacons_start.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 600 in
theorem victory60 : 2^TreeColors.sixtiethEntry < capacitor :=
  affordable Built.sim_sixtiethEntry (q:=300) (by decide) (by decide)

end
end Kinetic
