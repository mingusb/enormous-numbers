import KineticBlocks

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Radix_Term

def encode : TreeColors.Radix.Term → Signal
  | .zero => pair (digit 0) (digit 0)
  | .node x0 x1 => pair (digit 1) (pair (encode x0) (pair (encode x1) (digit 0)))

theorem unstamp {lft rgt : TreeColors.Radix.Term} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | zero =>
    cases rgt with
    | zero =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | node x0 x1 ih0 ih1 =>
    cases rgt with
    | node x0b x1b =>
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

instance : Code TreeColors.Radix.Term := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (∀ x0 x1, has w x0 → has w x1 → has w (pair (digit 1) (pair x0 (pair x1 (digit 0)))))

theorem correct : stable (field TreeColors.Radix.Term) := by
  refine ⟨?_,?_⟩
  · exact sent TreeColors.Radix.Term.zero
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Radix.Term) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Radix.Term) h1
    exact sent (TreeColors.Radix.Term.node x0b x1b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Radix.Term, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | zero => exact p0
  | node x0 x1 ih0 ih1 => exact p1 _ _ ih0 ih1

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

end Paint_Radix_Term

theorem Area.sim_Radix_Term : Area TreeColors.Radix.Term 20000 :=
  Area.closure Paint_Radix_Term.correct Paint_Radix_Term.covered Paint_Radix_Term.check

theorem Built.sim_Radix_Term_zero : Built TreeColors.Radix.Term.zero 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Radix_Term_node : Built TreeColors.Radix.Term.node 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Radix_Term
    apply Routed.abs Area.sim_Radix_Term
    exact (Trace.digit 1 _).pair (((Routed.var _ TreeColors.Radix.Term).wk TreeColors.Radix.Term).trace.pair ((Routed.var _ TreeColors.Radix.Term).trace.pair (Trace.zero _)))
  decide

theorem Built.sim_Radix_val : Built (@TreeColors.Radix.val) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr ((Area.sim_Radix_Term.localize (fun _ : Unit => digit 0)).arr h1)
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h8 := (h4.here).down h6
    let h14 := h6.every (((h8.call h7).call (Built.sim_Radix_Term_zero.localize h6.plus)).is (Live.nat 0 h6.plus))
    let h15 := Area.sim_Radix_Term.localize h6.plus
    let h17 := Area.sim_Radix_Term.localize h15.plus
    let h18 := h17.here
    let h22 := (h7.down h15).down h17
    let h23 := ((h8.down h15).down h17).call h22
    let h25 := (h15.here).down h17
    let h34 := (Built.add.localize h17.plus).call (((Built.power.localize h17.plus).call h22).call (h23.call h25))
    let h36 := h34.call (h23.call h18)
    let h38 := h17.every ((h23.call (((Built.sim_Radix_Term_node.localize h17.plus).call h25).call h18)).is h36)
    refine Live.close (Live.solve (h4.lam (h14.and (h6.every (h15.every h38)))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨z0,z1⟩
      funext p0 val
      induction val with
      | zero => rw [TreeColors.Radix.val.eq_1, z0]
      | node b0 b1 i0 i1 => rw [TreeColors.Radix.val.eq_2,z1,i0,i1];rfl
    rintro rfl
    exact ⟨@TreeColors.Radix.val.eq_1,@TreeColors.Radix.val.eq_2⟩
  decide

theorem Built.sim_Radix_Normal : Built (@TreeColors.Radix.Normal) (100000000000) := by
  apply Built.grow
  · let h3 := Area.prop.localize (fun _ : Unit => digit 0)
    let h4 := (Area.sim_Radix_Term.localize (fun _ : Unit => digit 0)).arr h3
    let h5 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h4
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h9 := (h5.here).down h7
    let h15 := h7.every (((h9.call h8).call (Built.sim_Radix_Term_zero.localize h7.plus)).is (Live.yes h7.plus))
    let h16 := Area.sim_Radix_Term.localize h7.plus
    let h18 := Area.sim_Radix_Term.localize h16.plus
    let h19 := h18.here
    let h23 := (h8.down h16).down h18
    let h24 := ((h9.down h16).down h18).call h23
    let h26 := (h16.here).down h18
    let h28 := ((Built.sim_Radix_Term_node.localize h18.plus).call h26).call h19
    let h34 := (Built.sim_Radix_val.localize h18.plus).call h23
    let h43 := ((Built.add.localize h18.plus).call (h34.call h26)).call (Live.nat 1 h18.plus)
    let h44 := ((Built.power.localize h18.plus).call h23).call h43
    let h47 := (h24.call h26).and ((h24.call h19).and (((Built.less.localize h18.plus).call (h34.call h28)).call h44))
    refine Live.close (Live.solve (h5.lam (h15.and (h7.every (h16.every (h18.every ((h24.call h28).is h47)))))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨z0,z1⟩
      funext p0 val
      induction val with
      | zero => rw [TreeColors.Radix.Normal.eq_1, z0]
      | node b0 b1 i0 i1 => rw [TreeColors.Radix.Normal.eq_2, z1, i0, i1]
    rintro rfl
    exact ⟨@TreeColors.Radix.Normal.eq_1,@TreeColors.Radix.Normal.eq_2⟩
  decide

end
end Kinetic
