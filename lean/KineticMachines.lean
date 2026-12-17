import KineticBoolean

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Query_Tree

def encode : TreeColors.Query.Tree → Signal
  | .leaf x0 => pair (digit 0) (pair (send x0) (digit 0))
  | .ask x0 x1 x2 => pair (digit 1) (pair (send x0) (pair (encode x1) (pair (encode x2) (digit 0))))

theorem unstamp {lft rgt : TreeColors.Query.Tree} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | leaf x0 =>
    cases rgt with
    | leaf x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | ask x0 x1 x2 ih1 ih2 =>
    cases rgt with
    | ask x0b x1b x2b =>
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

instance : Code TreeColors.Query.Tree := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0, has (field Bool) x0 → has w (pair (digit 0) (pair x0 (digit 0)))) ∧
  (∀ x0 x1 x2, has (field Nat) x0 → has w x1 → has w x2 → has w (pair (digit 1) (pair x0 (pair x1 (pair x2 (digit 0))))))

theorem correct : stable (field TreeColors.Query.Tree) := by
  refine ⟨?_,?_⟩
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Bool) h0
    exact sent (TreeColors.Query.Tree.leaf x0b)
  · intro x0 x1 x2 h0 h1 h2
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Query.Tree) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Query.Tree) h2
    exact sent (TreeColors.Query.Tree.ask x0b x1b x2b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Query.Tree, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | leaf x0 => exact p0 _ (sent x0)
  | ask x0 x1 x2 ih1 ih2 => exact p1 _ _ _ (sent x0) ih1 ih2

theorem check : Tells id stable 119970 := by
  apply Tells.grow
  · let h2 := (Trace.source (fun s : Signal => s)).relay
    let h3 := Trace.input (fun s : Signal => s)
    let h5 := h3.pair (Trace.zero (extend (fun s : Signal => s)))
    let h8 := (Area.bool.trace (extend (fun s : Signal => s))).inside h3
    let h14 := (h2.relay).relay
    let h15 := (h3.relay).relay
    let h16 := (Trace.input (extend (fun s : Signal => s))).relay
    let h17 := Trace.input (extend (extend (fun s : Signal => s)))
    let h21 := h15.pair (h16.pair (h17.pair (Trace.zero (extend (extend (extend (fun s : Signal => s)))))))
    let h24 := h14.inside h17
    let h25 := h24.ifThen (h14.inside ((Trace.digit 1 (extend (extend (extend (fun s : Signal => s))))).pair h21))
    let h28 := (Area.nat.trace (extend (extend (extend (fun s : Signal => s))))).inside h15
    let h32 := (((h28.ifThen ((h14.inside h16).ifThen h25)).forallWire).forallWire).forallWire
    let h33 := ((h8.ifThen (h2.inside ((Trace.digit 0 (extend (fun s : Signal => s))).pair h5))).forallWire).both h32
    exact h33
  decide

end Paint_Query_Tree

theorem Area.sim_Query_Tree : Area TreeColors.Query.Tree 120000 :=
  Area.closure Paint_Query_Tree.correct Paint_Query_Tree.covered Paint_Query_Tree.check

theorem Built.sim_Query_Tree_leaf : Built TreeColors.Query.Tree.leaf 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.bool
    exact (Trace.digit 0 _).pair ((Routed.var _ Bool).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Query_Tree_ask : Built TreeColors.Query.Tree.ask 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.sim_Query_Tree
    apply Routed.abs Area.sim_Query_Tree
    exact (Trace.digit 1 _).pair ((((Routed.var _ Nat).wk TreeColors.Query.Tree).wk TreeColors.Query.Tree).trace.pair (((Routed.var _ TreeColors.Query.Tree).wk TreeColors.Query.Tree).trace.pair ((Routed.var _ TreeColors.Query.Tree).trace.pair (Trace.zero _))))
  decide

namespace Paint_Scan_Box

def encode : TreeColors.Scan.Box → Signal
  | .mk x0 x1 x2 x3 => pair (digit 0) (pair (send x0) (pair (send x1) (pair (send x2) (pair (send x3) (digit 0)))))

theorem unstamp {lft rgt : TreeColors.Scan.Box} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | mk x0 x1 x2 x3 =>
    cases rgt with
    | mk x0b x1b x2b x3b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h3 : x3 = x3b := Code.exact (pairEq.mp q).1
      rw [h0, h1, h2, h3]

instance : Code TreeColors.Scan.Box := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0 x1 x2 x3, has (field TreeColors.Machine.Expr) x0 → has (field TreeColors.Machine.Expr) x1 → has (field TreeColors.Machine.Expr) x2 → has (field TreeColors.Machine.Expr) x3 → has w (pair (digit 0) (pair x0 (pair x1 (pair x2 (pair x3 (digit 0)))))))

theorem correct : stable (field TreeColors.Scan.Box) := by
  intro x0 x1 x2 x3 h0 h1 h2 h3
  obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
  obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h1
  obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h2
  obtain ⟨x3b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h3
  exact sent (TreeColors.Scan.Box.mk x0b x1b x2b x3b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Scan.Box, has w (send val) := by
  rintro w p0 val
  induction val with
  | mk x0 x1 x2 x3 => exact p0 _ _ _ _ (sent x0) (sent x1) (sent x2) (sent x3)

theorem check : Tells id stable 119970 := by
  apply Tells.grow
  · let h12 := (((Trace.input (fun s : Signal => s)).relay).relay).relay
    let h13 := ((Trace.input (extend (fun s : Signal => s))).relay).relay
    let h14 := (Trace.input (extend (extend (fun s : Signal => s)))).relay
    let h15 := Trace.input (extend (extend (extend (fun s : Signal => s))))
    let h19 := h13.pair (h14.pair (h15.pair (Trace.zero (extend (extend (extend (extend (fun s : Signal => s))))))))
    let h21 := (Trace.digit 0 (extend (extend (extend (extend (fun s : Signal => s)))))).pair (h12.pair h19)
    let h23 := (Area.sim_Machine_Expr.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h15
    let h24 := h23.ifThen ((((((Trace.source (fun s : Signal => s)).relay).relay).relay).relay).inside h21)
    let h25 := (Area.sim_Machine_Expr.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h14
    let h27 := (Area.sim_Machine_Expr.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h13
    let h29 := (Area.sim_Machine_Expr.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h12
    exact (((((h29.ifThen (h27.ifThen (h25.ifThen h24))).forallWire).forallWire).forallWire).forallWire)
  decide

end Paint_Scan_Box

theorem Area.sim_Scan_Box : Area TreeColors.Scan.Box 120000 :=
  Area.closure Paint_Scan_Box.correct Paint_Scan_Box.covered Paint_Scan_Box.check

theorem Built.sim_Scan_Box_mk : Built TreeColors.Scan.Box.mk 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 0 _).pair (((((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair ((((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair (((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _)))))
  decide

namespace Paint_Hydra_Head

def encode : TreeColors.Hydra.Head → Signal
  | .tip => pair (digit 0) (digit 0)
  | .grow x0 => pair (digit 1) (pair (encode x0) (digit 0))
  | .fan x0 => pair (digit 2) (pair (graph (fun i => encode (x0 i))) (digit 0))

theorem unstamp {lft rgt : TreeColors.Hydra.Head} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | tip =>
    cases rgt with
    | tip =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | grow x0 ih0 =>
    cases rgt with
    | grow x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      rw [h0]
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

instance : Code TreeColors.Hydra.Head := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (∀ x0, has w x0 → has w (pair (digit 1) (pair x0 (digit 0)))) ∧
  (∀ x0, layerIn w x0 → has w (pair (digit 2) (pair x0 (digit 0))))

theorem correct : stable (field TreeColors.Hydra.Head) := by
  refine ⟨?_,?_,?_⟩
  · exact sent TreeColors.Hydra.Head.tip
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Hydra.Head) h0
    exact sent (TreeColors.Hydra.Head.grow x0b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := unmap (α:=TreeColors.Hydra.Head) h0
    exact sent (TreeColors.Hydra.Head.fan x0b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Hydra.Head, has w (send val) := by
  rintro w ⟨p0,p1,p2⟩ val
  induction val with
  | tip => exact p0
  | grow x0 ih0 => exact p1 _ ih0
  | fan x0 ih0 => exact p2 _ (mappedIn x0 w ih0)

theorem check : Tells id stable 119970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h5 := h1.relay
    let h6 := Trace.input (fun s : Signal => s)
    let h8 := h6.pair (Trace.zero (extend (fun s : Signal => s)))
    let h13 := ((h5.inside h6).ifThen (h5.inside ((Trace.digit 1 (extend (fun s : Signal => s))).pair h8))).forallWire
    let h18 := ((h5.layer h6).ifThen (h5.inside ((Trace.digit 2 (extend (fun s : Signal => s))).pair h8))).forallWire
    let h19 := h13.both h18
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair (Trace.zero (fun s : Signal => s)))).both h19)
  decide

end Paint_Hydra_Head

theorem Area.sim_Hydra_Head : Area TreeColors.Hydra.Head 120000 :=
  Area.closure Paint_Hydra_Head.correct Paint_Hydra_Head.covered Paint_Hydra_Head.check

theorem Built.sim_Hydra_Head_tip : Built TreeColors.Hydra.Head.tip 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Hydra_Head_grow : Built TreeColors.Hydra.Head.grow 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Hydra_Head
    exact (Trace.digit 1 _).pair ((Routed.var _ TreeColors.Hydra.Head).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Hydra_Head_fan : Built TreeColors.Hydra.Head.fan 10000000 := by
  apply Built.grow
  · apply Routed.abs (Area.nat.arr Area.sim_Hydra_Head)
    exact (Trace.digit 2 _).pair ((Routed.var _ (Nat → TreeColors.Hydra.Head)).trace.pair (Trace.zero _))
  decide

end
end Kinetic
