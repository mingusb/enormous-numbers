import KineticClosure

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Machine_Expr

def encode : TreeColors.Machine.Expr → Signal
  | .zero => pair (digit 0) (digit 0)
  | .x => pair (digit 1) (digit 0)
  | .y => pair (digit 2) (digit 0)
  | .z => pair (digit 3) (digit 0)
  | .inc x0 => pair (digit 4) (pair (encode x0) (digit 0))
  | .dec x0 => pair (digit 5) (pair (encode x0) (digit 0))
  | .mul x0 x1 => pair (digit 6) (pair (encode x0) (pair (encode x1) (digit 0)))
  | .test x0 x1 x2 => pair (digit 7) (pair (encode x0) (pair (encode x1) (pair (encode x2) (digit 0))))
  | .call x0 x1 x2 => pair (digit 8) (pair (encode x0) (pair (encode x1) (pair (encode x2) (digit 0))))

theorem unstamp {lft rgt : TreeColors.Machine.Expr} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | zero =>
    cases rgt with
    | zero =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | x =>
    cases rgt with
    | x =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | y =>
    cases rgt with
    | y =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | z =>
    cases rgt with
    | z =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | inc x0 ih0 =>
    cases rgt with
    | inc x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | dec x0 ih0 =>
    cases rgt with
    | dec x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | mul x0 x1 ih0 ih1 =>
    cases rgt with
    | mul x0b x1b =>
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
  | test x0 x1 x2 ih0 ih1 ih2 =>
    cases rgt with
    | test x0b x1b x2b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := ih1 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := ih2 (pairEq.mp q).1
      rw [h0, h1, h2]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | call x0 x1 x2 ih0 ih1 ih2 =>
    cases rgt with
    | call x0b x1b x2b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := ih1 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := ih2 (pairEq.mp q).1
      rw [h0, h1, h2]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Machine.Expr := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (has w (pair (digit 1) (digit 0))) ∧
  (has w (pair (digit 2) (digit 0))) ∧
  (has w (pair (digit 3) (digit 0))) ∧
  (∀ x0, has w x0 → has w (pair (digit 4) (pair x0 (digit 0)))) ∧
  (∀ x0, has w x0 → has w (pair (digit 5) (pair x0 (digit 0)))) ∧
  (∀ x0 x1, has w x0 → has w x1 → has w (pair (digit 6) (pair x0 (pair x1 (digit 0))))) ∧
  (∀ x0 x1 x2, has w x0 → has w x1 → has w x2 → has w (pair (digit 7) (pair x0 (pair x1 (pair x2 (digit 0)))))) ∧
  (∀ x0 x1 x2, has w x0 → has w x1 → has w x2 → has w (pair (digit 8) (pair x0 (pair x1 (pair x2 (digit 0))))))

theorem correct : stable (field TreeColors.Machine.Expr) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact sent TreeColors.Machine.Expr.zero
  · exact sent TreeColors.Machine.Expr.x
  · exact sent TreeColors.Machine.Expr.y
  · exact sent TreeColors.Machine.Expr.z
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    exact sent (TreeColors.Machine.Expr.inc x0b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    exact sent (TreeColors.Machine.Expr.dec x0b)
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h1
    exact sent (TreeColors.Machine.Expr.mul x0b x1b)
  · intro x0 x1 x2 h0 h1 h2
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h2
    exact sent (TreeColors.Machine.Expr.test x0b x1b x2b)
  · intro x0 x1 x2 h0 h1 h2
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h2
    exact sent (TreeColors.Machine.Expr.call x0b x1b x2b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Machine.Expr, has w (send val) := by
  rintro w ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8⟩ val
  induction val with
  | zero => exact p0
  | x => exact p1
  | y => exact p2
  | z => exact p3
  | inc x0 ih0 => exact p4 _ ih0
  | dec x0 ih0 => exact p5 _ ih0
  | mul x0 x1 ih0 ih1 => exact p6 _ _ ih0 ih1
  | test x0 x1 x2 ih0 ih1 ih2 => exact p7 _ _ _ ih0 ih1 ih2
  | call x0 x1 x2 ih0 ih1 ih2 => exact p8 _ _ _ ih0 ih1 ih2

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h2 := Trace.zero (fun s : Signal => s)
    let h11 := h1.relay
    let h12 := Trace.input (fun s : Signal => s)
    let h14 := h12.pair (Trace.zero (extend (fun s : Signal => s)))
    let h17 := h11.inside h12
    let h19 := (h17.ifThen (h11.inside ((Trace.digit 4 (extend (fun s : Signal => s))).pair h14))).forallWire
    let h23 := (h17.ifThen (h11.inside ((Trace.digit 5 (extend (fun s : Signal => s))).pair h14))).forallWire
    let h24 := h11.relay
    let h25 := h12.relay
    let h26 := Trace.input (extend (fun s : Signal => s))
    let h29 := h25.pair (h26.pair (Trace.zero (extend (extend (fun s : Signal => s)))))
    let h33 := (h24.inside h26).ifThen (h24.inside ((Trace.digit 6 (extend (extend (fun s : Signal => s)))).pair h29))
    let h38 := h24.relay
    let h39 := h25.relay
    let h40 := h26.relay
    let h41 := Trace.input (extend (extend (fun s : Signal => s)))
    let h45 := h39.pair (h40.pair (h41.pair (Trace.zero (extend (extend (extend (fun s : Signal => s)))))))
    let h48 := h38.inside h41
    let h49 := h48.ifThen (h38.inside ((Trace.digit 7 (extend (extend (extend (fun s : Signal => s))))).pair h45))
    let h50 := h38.inside h40
    let h52 := h38.inside h39
    let h59 := h48.ifThen (h38.inside ((Trace.digit 8 (extend (extend (extend (fun s : Signal => s))))).pair h45))
    let h64 := (((h52.ifThen (h50.ifThen h59)).forallWire).forallWire).forallWire
    let h65 := ((((h52.ifThen (h50.ifThen h49)).forallWire).forallWire).forallWire).both h64
    let h68 := h19.both (h23.both (((((h24.inside h25).ifThen h33).forallWire).forallWire).both h65))
    let h69 := (h1.inside ((Trace.digit 3 (fun s : Signal => s)).pair h2)).both h68
    let h70 := (h1.inside ((Trace.digit 2 (fun s : Signal => s)).pair h2)).both h69
    let h71 := (h1.inside ((Trace.digit 1 (fun s : Signal => s)).pair h2)).both h70
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair h2)).both h71)
  decide

end Paint_Machine_Expr

theorem Area.sim_Machine_Expr : Area TreeColors.Machine.Expr 20000 :=
  Area.closure Paint_Machine_Expr.correct Paint_Machine_Expr.covered Paint_Machine_Expr.check

theorem Built.sim_Machine_Expr_zero : Built TreeColors.Machine.Expr.zero 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Machine_Expr_x : Built TreeColors.Machine.Expr.x 10000000 := by
  apply Built.grow
  · exact (Trace.digit 1 _).pair (Trace.zero _)
  decide

theorem Built.sim_Machine_Expr_y : Built TreeColors.Machine.Expr.y 10000000 := by
  apply Built.grow
  · exact (Trace.digit 2 _).pair (Trace.zero _)
  decide

theorem Built.sim_Machine_Expr_z : Built TreeColors.Machine.Expr.z 10000000 := by
  apply Built.grow
  · exact (Trace.digit 3 _).pair (Trace.zero _)
  decide

theorem Built.sim_Machine_Expr_inc : Built TreeColors.Machine.Expr.inc 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 4 _).pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Machine_Expr_dec : Built TreeColors.Machine.Expr.dec 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 5 _).pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Machine_Expr_mul : Built TreeColors.Machine.Expr.mul 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 6 _).pair (((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _)))
  decide

theorem Built.sim_Machine_Expr_test : Built TreeColors.Machine.Expr.test 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 7 _).pair ((((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair (((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _))))
  decide

theorem Built.sim_Machine_Expr_call : Built TreeColors.Machine.Expr.call 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 8 _).pair ((((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair (((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _))))
  decide

end
end Kinetic
