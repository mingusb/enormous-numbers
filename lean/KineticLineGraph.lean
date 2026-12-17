import KineticArcs

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_FlatArc_Vertex

def encode : TreeColors.FlatArc.Vertex → Signal
  | .point x0 => pair (digit 0) (pair (send x0) (digit 0))
  | .arc x0 x1 => pair (digit 1) (pair (encode x0) (pair (encode x1) (digit 0)))

theorem unstamp {lft rgt : TreeColors.FlatArc.Vertex} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | point x0 =>
    cases rgt with
    | point x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | arc x0 x1 ih0 ih1 =>
    cases rgt with
    | arc x0b x1b =>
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

instance : Code TreeColors.FlatArc.Vertex := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0, has (field Nat) x0 → has w (pair (digit 0) (pair x0 (digit 0)))) ∧
  (∀ x0 x1, has w x0 → has w x1 → has w (pair (digit 1) (pair x0 (pair x1 (digit 0)))))

theorem correct : stable (field TreeColors.FlatArc.Vertex) := by
  refine ⟨?_,?_⟩
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (TreeColors.FlatArc.Vertex.point x0b)
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.FlatArc.Vertex) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.FlatArc.Vertex) h1
    exact sent (TreeColors.FlatArc.Vertex.arc x0b x1b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.FlatArc.Vertex, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | point x0 => exact p0 _ (sent x0)
  | arc x0 x1 ih0 ih1 => exact p1 _ _ ih0 ih1

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h2 := (Trace.source (fun s : Signal => s)).relay
    let h3 := Trace.input (fun s : Signal => s)
    let h5 := h3.pair (Trace.zero (extend (fun s : Signal => s)))
    let h8 := (Area.nat.trace (extend (fun s : Signal => s))).inside h3
    let h11 := h2.relay
    let h12 := h3.relay
    let h13 := Trace.input (extend (fun s : Signal => s))
    let h16 := h12.pair (h13.pair (Trace.zero (extend (extend (fun s : Signal => s)))))
    let h20 := (h11.inside h13).ifThen (h11.inside ((Trace.digit 1 (extend (extend (fun s : Signal => s)))).pair h16))
    let h24 := (((h11.inside h12).ifThen h20).forallWire).forallWire
    let h25 := ((h8.ifThen (h2.inside ((Trace.digit 0 (extend (fun s : Signal => s))).pair h5))).forallWire).both h24
    exact h25
  decide

end Paint_FlatArc_Vertex

theorem Area.sim_FlatArc_Vertex : Area TreeColors.FlatArc.Vertex 20000 :=
  Area.closure Paint_FlatArc_Vertex.correct Paint_FlatArc_Vertex.covered Paint_FlatArc_Vertex.check

theorem Built.sim_FlatArc_Vertex_point : Built TreeColors.FlatArc.Vertex.point 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 0 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide

theorem Built.sim_FlatArc_Vertex_arc : Built TreeColors.FlatArc.Vertex.arc 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_FlatArc_Vertex
    apply Routed.abs Area.sim_FlatArc_Vertex
    exact (Trace.digit 1 _).pair (((Routed.var _ TreeColors.FlatArc.Vertex).wk TreeColors.FlatArc.Vertex).trace.pair ((Routed.var _ TreeColors.FlatArc.Vertex).trace.pair (Trace.zero _)))
  decide

theorem Built.sim_FlatArc_link : Built (@TreeColors.FlatArc.link) (1000000000) := by
  apply Built.grow
  · let h1 := Area.sim_FlatArc_Vertex.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_FlatArc_Vertex.localize h1.plus
    let h4 := h3.here
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h9 := (h1.here).down h3
    let h12 := Built.sim_FlatArc_Vertex_point.localize h7.plus
    let h13 := (h5.here).down h7
    let h23 := (((h4.down h5).down h7).is (h12.call h8)).and (((Built.less.localize h7.plus).call h13).call h8)
    let h27 := Area.sim_FlatArc_Vertex.localize h3.plus
    let h29 := Area.sim_FlatArc_Vertex.localize h27.plus
    let h31 := Area.sim_FlatArc_Vertex.localize h29.plus
    let h36 := Built.sim_FlatArc_Vertex_arc.localize h31.plus
    let h40 := (h29.here).down h31
    let h48 := (((h4.down h27).down h29).down h31).is ((h36.call h40).call (h31.here))
    let h49 := ((((h9.down h27).down h29).down h31).is ((h36.call (((h27.here).down h29).down h31)).call h40)).and h48
    let h52 := h27.any (h29.any (h31.any h49))
    exact Live.close (h1.lam (h3.lam ((h5.any (h7.any ((((h9.down h5).down h7).is (h12.call h13)).and h23))).or h52)))
  decide

theorem Built.sim_FlatArc_valid : Built (@TreeColors.FlatArc.valid) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.prop.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (h1.arr ((Area.sim_FlatArc_Vertex.localize (fun _ : Unit => digit 0)).arr h3))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.sim_FlatArc_Vertex.localize h8.plus
    let h11 := h10.here
    let h13 := ((h6.here).down h8).down h10
    let h14 := (h8.here).down h10
    let h19 := Area.nat.localize h10.plus
    let h20 := h19.here
    let h21 := h11.down h19
    let h27 := h14.down h19
    let h28 := ((Built.less.localize h19.plus).call h20).call h27
    let h30 := h19.any ((h21.is ((Built.sim_FlatArc_Vertex_point.localize h19.plus).call h20)).and h28)
    let h34 := h13.down h19
    let h39 := Area.sim_FlatArc_Vertex.localize h19.plus
    let h41 := Area.sim_FlatArc_Vertex.localize h39.plus
    let h42 := h41.here
    let h46 := (h39.here).down h41
    let h49 := ((h21.down h39).down h41).is (((Built.sim_FlatArc_Vertex_arc.localize h41.plus).call h46).call h42)
    let h57 := (((h34.down h39).down h41).call ((h27.down h39).down h41)).call ((h20.down h39).down h41)
    let h63 := (h57.call h42).and (((Built.sim_FlatArc_link.localize h41.plus).call h46).call h42)
    let h68 := (((h34.call h27).call (h20.succ)).call h21).is (h39.any (h41.any (h49.and ((h57.call h46).and h63))))
    let h71 := h8.every (h10.every (h19.every h68))
    let h73 := h6.lam ((h8.every (h10.every ((((h13.call h14).call (Live.nat 0 h10.plus)).call h11).is h30))).and h71)
    refine Live.close (Live.solve h73 ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m a2
      induction m generalizing a2 with
      | zero => rw [TreeColors.FlatArc.valid.eq_1,t0]
      | succ m ih => rw [TreeColors.FlatArc.valid.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.FlatArc.valid.eq_1,@TreeColors.FlatArc.valid.eq_2⟩
  decide

theorem Built.sim_FlatArc_colorable : Built (@TreeColors.FlatArc.colorable) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h9 := (Area.sim_FlatArc_Vertex.localize h5.plus).arr (Area.nat.localize h5.plus)
    let h11 := Area.sim_FlatArc_Vertex.localize h9.plus
    let h12 := h11.here
    let h15 := ((h5.here).down h9).down h11
    let h20 := ((((h1.here).down h3).down h5).down h9).down h11
    let h24 := (h9.here).down h11
    let h30 := ((Built.less.localize h11.plus).call (h24.call h12)).call ((((h3.here).down h5).down h9).down h11)
    let h32 := h11.every (((((Built.sim_FlatArc_valid.localize h11.plus).call h15).call h20).call h12).imp h30)
    let h33 := Area.sim_FlatArc_Vertex.localize h11.plus
    let h34 := h33.here
    let h39 := ((Built.sim_FlatArc_valid.localize h33.plus).call (h15.down h33)).call (h20.down h33)
    let h40 := h12.down h33
    let h46 := h24.down h33
    let h50 := ((h46.call h40).is (h46.call h34)).neg
    let h52 := (h39.call h34).imp ((((Built.sim_FlatArc_link.localize h33.plus).call h40).call h34).imp h50)
    exact Live.close (h1.lam (h3.lam (h5.lam (h9.any (h32.and (h11.every (h33.every ((h39.call h40).imp h52))))))))
  decide

theorem Built.sim_Shifts_possible : Built (@TreeColors.Shifts.possible) (10000000000000) := by
  apply Built.grow
  · refine Live.close (Live.congr (Built.sim_FlatArc_colorable.localize (fun _ : Unit => digit 0)) ?_)
    intro _;funext r m N;exact propext (TreeColors.FlatArc.same r m N)
  decide

theorem Built.sim_Shifts_limit : Built (@TreeColors.Shifts.limit) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h9 := ((Built.sim_Shifts_possible.localize h3.plus).call ((h1.here).down h3)).call (h3.here)
    exact Live.close (h1.lam (h3.lam ((Built.peak.localize h3.plus).call h9)))
  decide

theorem Built.sim_Shifts_width : Built (@TreeColors.Shifts.width) (100000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h6 := (Built.sim_Queue_wait.localize h1.plus).call h2
    exact Live.close (h1.lam (((Built.sim_Shifts_limit.localize h1.plus).call h2).call h6))
  decide

theorem Built.sim_seventyThirdEntry : Built (@TreeColors.seventyThirdEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventySecondEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Shifts_width.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 704 in
theorem victory73 : 2^TreeColors.seventyThirdEntry < capacitor :=
  affordable Built.sim_seventyThirdEntry (q:=352) (by decide) (by decide)

end
end Kinetic
