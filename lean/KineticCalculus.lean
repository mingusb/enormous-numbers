import KineticSums

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Calculus_Ty

def encode : TreeColors.Calculus.Ty → Signal
  | .nat => pair (digit 0) (digit 0)
  | .fn x0 x1 => pair (digit 1) (pair (encode x0) (pair (encode x1) (digit 0)))

theorem unstamp {lft rgt : TreeColors.Calculus.Ty} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | nat =>
    cases rgt with
    | nat =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | fn x0 x1 ih0 ih1 =>
    cases rgt with
    | fn x0b x1b =>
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

instance : Code TreeColors.Calculus.Ty := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (∀ x0 x1, has w x0 → has w x1 → has w (pair (digit 1) (pair x0 (pair x1 (digit 0)))))

theorem correct : stable (field TreeColors.Calculus.Ty) := by
  refine ⟨?_,?_⟩
  · exact sent TreeColors.Calculus.Ty.nat
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Calculus.Ty) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Calculus.Ty) h1
    exact sent (TreeColors.Calculus.Ty.fn x0b x1b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Calculus.Ty, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | nat => exact p0
  | fn x0 x1 ih0 ih1 => exact p1 _ _ ih0 ih1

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

end Paint_Calculus_Ty

theorem Area.sim_Calculus_Ty : Area TreeColors.Calculus.Ty 20000 :=
  Area.closure Paint_Calculus_Ty.correct Paint_Calculus_Ty.covered Paint_Calculus_Ty.check

theorem Built.sim_Calculus_Ty_nat : Built TreeColors.Calculus.Ty.nat 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Calculus_Ty_fn : Built TreeColors.Calculus.Ty.fn 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Calculus_Ty
    apply Routed.abs Area.sim_Calculus_Ty
    exact (Trace.digit 1 _).pair (((Routed.var _ TreeColors.Calculus.Ty).wk TreeColors.Calculus.Ty).trace.pair ((Routed.var _ TreeColors.Calculus.Ty).trace.pair (Trace.zero _)))
  decide

namespace Paint_Calculus_Code

def encode : TreeColors.Calculus.Code → Signal
  | .zero => pair (digit 0) (digit 0)
  | .inc => pair (digit 1) (digit 0)
  | .K => pair (digit 2) (digit 0)
  | .S => pair (digit 3) (digit 0)
  | .iter => pair (digit 4) (digit 0)
  | .app x0 x1 => pair (digit 5) (pair (encode x0) (pair (encode x1) (digit 0)))

theorem unstamp {lft rgt : TreeColors.Calculus.Code} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | zero =>
    cases rgt with
    | zero =>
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
  | K =>
    cases rgt with
    | K =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | S =>
    cases rgt with
    | S =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | iter =>
    cases rgt with
    | iter =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | app x0 x1 ih0 ih1 =>
    cases rgt with
    | app x0b x1b =>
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

instance : Code TreeColors.Calculus.Code := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (has w (pair (digit 1) (digit 0))) ∧
  (has w (pair (digit 2) (digit 0))) ∧
  (has w (pair (digit 3) (digit 0))) ∧
  (has w (pair (digit 4) (digit 0))) ∧
  (∀ x0 x1, has w x0 → has w x1 → has w (pair (digit 5) (pair x0 (pair x1 (digit 0)))))

theorem correct : stable (field TreeColors.Calculus.Code) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact sent TreeColors.Calculus.Code.zero
  · exact sent TreeColors.Calculus.Code.inc
  · exact sent TreeColors.Calculus.Code.K
  · exact sent TreeColors.Calculus.Code.S
  · exact sent TreeColors.Calculus.Code.iter
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Calculus.Code) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Calculus.Code) h1
    exact sent (TreeColors.Calculus.Code.app x0b x1b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Calculus.Code, has w (send val) := by
  rintro w ⟨p0,p1,p2,p3,p4,p5⟩ val
  induction val with
  | zero => exact p0
  | inc => exact p1
  | K => exact p2
  | S => exact p3
  | iter => exact p4
  | app x0 x1 ih0 ih1 => exact p5 _ _ ih0 ih1

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h2 := Trace.zero (fun s : Signal => s)
    let h15 := (h1.relay).relay
    let h16 := (Trace.input (fun s : Signal => s)).relay
    let h17 := Trace.input (extend (fun s : Signal => s))
    let h20 := h16.pair (h17.pair (Trace.zero (extend (extend (fun s : Signal => s)))))
    let h24 := (h15.inside h17).ifThen (h15.inside ((Trace.digit 5 (extend (extend (fun s : Signal => s)))).pair h20))
    let h28 := (((h15.inside h16).ifThen h24).forallWire).forallWire
    let h29 := (h1.inside ((Trace.digit 4 (fun s : Signal => s)).pair h2)).both h28
    let h30 := (h1.inside ((Trace.digit 3 (fun s : Signal => s)).pair h2)).both h29
    let h31 := (h1.inside ((Trace.digit 2 (fun s : Signal => s)).pair h2)).both h30
    let h32 := (h1.inside ((Trace.digit 1 (fun s : Signal => s)).pair h2)).both h31
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair h2)).both h32)
  decide

end Paint_Calculus_Code

theorem Area.sim_Calculus_Code : Area TreeColors.Calculus.Code 20000 :=
  Area.closure Paint_Calculus_Code.correct Paint_Calculus_Code.covered Paint_Calculus_Code.check

theorem Built.sim_Calculus_Code_zero : Built TreeColors.Calculus.Code.zero 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Calculus_Code_inc : Built TreeColors.Calculus.Code.inc 10000000 := by
  apply Built.grow
  · exact (Trace.digit 1 _).pair (Trace.zero _)
  decide

theorem Built.sim_Calculus_Code_K : Built TreeColors.Calculus.Code.K 10000000 := by
  apply Built.grow
  · exact (Trace.digit 2 _).pair (Trace.zero _)
  decide

theorem Built.sim_Calculus_Code_S : Built TreeColors.Calculus.Code.S 10000000 := by
  apply Built.grow
  · exact (Trace.digit 3 _).pair (Trace.zero _)
  decide

theorem Built.sim_Calculus_Code_iter : Built TreeColors.Calculus.Code.iter 10000000 := by
  apply Built.grow
  · exact (Trace.digit 4 _).pair (Trace.zero _)
  decide

theorem Built.sim_Calculus_Code_app : Built TreeColors.Calculus.Code.app 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Calculus_Code
    apply Routed.abs Area.sim_Calculus_Code
    exact (Trace.digit 5 _).pair (((Routed.var _ TreeColors.Calculus.Code).wk TreeColors.Calculus.Code).trace.pair ((Routed.var _ TreeColors.Calculus.Code).trace.pair (Trace.zero _)))
  decide

theorem Built.sim_Calculus_Typed : Built (@TreeColors.Calculus.Typed) (10000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Calculus_Code.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Calculus_Ty.localize h1.plus
    let h8 := (Area.sim_Calculus_Ty.localize h3.plus).arr (Area.prop.localize h3.plus)
    let h9 := (Area.sim_Calculus_Code.localize h3.plus).arr h8
    let h10 := h9.here
    let h13 := Built.sim_Calculus_Ty_nat.localize h9.plus
    let h19 := ((Built.sim_Calculus_Ty_fn.localize h9.plus).call h13).call h13
    let h21 := Area.sim_Calculus_Ty.localize h9.plus
    let h22 := h21.here
    let h23 := Area.sim_Calculus_Ty.localize h21.plus
    let h24 := h23.here
    let h25 := h10.down h21
    let h26 := h25.down h23
    let h29 := Built.sim_Calculus_Ty_fn.localize h23.plus
    let h30 := h22.down h23
    let h34 := (h29.call h30).call ((h29.call h24).call h30)
    let h38 := Area.sim_Calculus_Ty.localize h23.plus
    let h39 := h38.here
    let h43 := Built.sim_Calculus_Ty_fn.localize h38.plus
    let h45 := h43.call (h30.down h38)
    let h46 := h24.down h38
    let h55 := (h43.call (h45.call ((h43.call h46).call h39))).call ((h43.call (h45.call h46)).call (h45.call h39))
    let h58 := h23.every (h38.every (((h26.down h38).call (Built.sim_Calculus_Code_S.localize h38.plus)).call h55))
    let h62 := Built.sim_Calculus_Ty_fn.localize h21.plus
    let h63 := h62.call h22
    let h69 := (h62.call (h63.call h22)).call ((h62.call (Built.sim_Calculus_Ty_nat.localize h21.plus)).call h22)
    let h73 := Area.sim_Calculus_Code.localize h9.plus
    let h75 := Area.sim_Calculus_Code.localize h73.plus
    let h77 := Area.sim_Calculus_Ty.localize h75.plus
    let h79 := Area.sim_Calculus_Ty.localize h77.plus
    let h80 := h79.here
    let h84 := (((h10.down h73).down h75).down h77).down h79
    let h87 := (((h73.here).down h75).down h77).down h79
    let h90 := (h77.here).down h79
    let h95 := ((h75.here).down h77).down h79
    let h102 := (h84.call (((Built.sim_Calculus_Code_app.localize h79.plus).call h87).call h95)).call h80
    let h103 := ((h84.call h95).call h90).imp h102
    let h104 := ((h84.call h87).call (((Built.sim_Calculus_Ty_fn.localize h79.plus).call h90).call h80)).imp h103
    let h113 := (h10.call (((h1.here).down h3).down h9)).call ((h3.here).down h9)
    let h114 := (h73.every (h75.every (h77.every (h79.every h104)))).imp h113
    let h115 := (h21.every ((h25.call (Built.sim_Calculus_Code_iter.localize h21.plus)).call (h63.call h69))).imp h114
    let h116 := (h21.every h58).imp h115
    let h117 := (h21.every (h23.every ((h26.call (Built.sim_Calculus_Code_K.localize h23.plus)).call h34))).imp h116
    let h118 := ((h10.call (Built.sim_Calculus_Code_inc.localize h9.plus)).call h19).imp h117
    let h121 := h3.lam (h9.every (((h10.call (Built.sim_Calculus_Code_zero.localize h9.plus)).call h13).imp h118))
    refine Live.close (Live.congr (h1.lam h121) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Calculus.Typed) (@TreeColors.Calculus.Typed.z) (@TreeColors.Calculus.Typed.s)
        (@TreeColors.Calculus.Typed.k) (@TreeColors.Calculus.Typed.sub) (@TreeColors.Calculus.Typed.it)
        (@TreeColors.Calculus.Typed.ap)
    intro m r h0 h1 h2 h3 h4 h5
    induction m with
    | @z => exact h0
    | @s => exact h1
    | @k x0 x1 => exact h2 x0 x1
    | @sub x0 x1 x2 => exact h3 x0 x1 x2
    | @it x0 => exact h4 x0
    | @ap x0 x1 x2 x3 _x4 _x5 ih0 ih1 => exact h5 x0 x1 x2 x3 ih0 ih1
  decide

theorem Built.sim_Calculus_Step : Built (@TreeColors.Calculus.Step) (10000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Calculus_Code.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Calculus_Code.localize h1.plus
    let h5 := Area.sim_Calculus_Code.localize h3.plus
    let h8 := h5.arr (h5.arr (Area.prop.localize h3.plus))
    let h9 := h8.here
    let h10 := Area.sim_Calculus_Code.localize h8.plus
    let h12 := Area.sim_Calculus_Code.localize h10.plus
    let h13 := h12.here
    let h15 := (h9.down h10).down h12
    let h16 := (h10.here).down h12
    let h17 := h15.call h16
    let h18 := Built.sim_Calculus_Code_app.localize h12.plus
    let h24 := h17.call ((h18.call ((h18.call (Built.sim_Calculus_Code_K.localize h12.plus)).call h16)).call h13)
    let h27 := Area.sim_Calculus_Code.localize h12.plus
    let h28 := h27.here
    let h29 := h15.down h27
    let h30 := Built.sim_Calculus_Code_app.localize h27.plus
    let h31 := h16.down h27
    let h33 := (h30.call h31).call h28
    let h35 := h13.down h27
    let h36 := h30.call h35
    let h37 := h36.call h28
    let h45 := h30.call ((h30.call ((h30.call (Built.sim_Calculus_Code_S.localize h27.plus)).call h31)).call h35)
    let h56 := h18.call ((h18.call ((h18.call (Built.sim_Calculus_Code_iter.localize h12.plus)).call h16)).call h13)
    let h67 := h30.call ((h30.call ((h30.call (Built.sim_Calculus_Code_iter.localize h27.plus)).call h31)).call h35)
    let h74 := h67.call ((h30.call (Built.sim_Calculus_Code_inc.localize h27.plus)).call h28)
    let h80 := (h29.call h31).call h35
    let h87 := h30.call h28
    let h100 := (h9.call (((h1.here).down h3).down h8)).call ((h3.here).down h8)
    let h101 := (h10.every (h12.every (h27.every (h80.imp ((h29.call (h87.call h31)).call (h87.call h35)))))).imp h100
    let h102 := (h10.every (h12.every (h27.every (h80.imp ((h29.call h33).call h37))))).imp h101
    let h103 := (h10.every (h12.every (h27.every ((h29.call (h36.call (h67.call h28))).call h74)))).imp h102
    let h104 := (h10.every (h12.every (h17.call (h56.call (Built.sim_Calculus_Code_zero.localize h12.plus))))).imp h103
    let h105 := (h10.every (h12.every (h27.every ((h29.call ((h30.call h33).call h37)).call (h45.call h28))))).imp h104
    refine Live.close (Live.congr (h1.lam (h3.lam (h8.every ((h10.every (h12.every h24)).imp h105)))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Calculus.Step) (@TreeColors.Calculus.Step.drop) (@TreeColors.Calculus.Step.dist)
        (@TreeColors.Calculus.Step.stop) (@TreeColors.Calculus.Step.more) (@TreeColors.Calculus.Step.left)
        (@TreeColors.Calculus.Step.right)
    intro m r h0 h1 h2 h3 h4 h5
    induction m with
    | @drop x0 x1 => exact h0 x0 x1
    | @dist x0 x1 x2 => exact h1 x0 x1 x2
    | @stop x0 x1 => exact h2 x0 x1
    | @more x0 x1 x2 => exact h3 x0 x1 x2
    | @left x0 x1 x2 _x3 ih0 => exact h4 x0 x1 x2 ih0
    | @right x0 x1 x2 _x3 ih0 => exact h5 x0 x1 x2 ih0
  decide

theorem Built.sim_Calculus_size : Built (@TreeColors.Calculus.size) (10000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (Area.sim_Calculus_Code.localize (fun _ : Unit => digit 0)).arr h2
    let h5 := Area.sim_Calculus_Code.localize h3.plus
    let h6 := h5.here
    let h7 := Area.sim_Calculus_Code.localize h5.plus
    let h8 := h7.here
    let h9 := (h3.here).down h5
    let h10 := h9.down h7
    let h12 := h6.down h7
    let h16 := Built.add.localize h7.plus
    let h23 := (h16.call ((h16.call (h10.call h12)).call (h10.call h8))).call (Live.nat 1 h7.plus)
    let h25 := h7.every ((h10.call (((Built.sim_Calculus_Code_app.localize h7.plus).call h12).call h8)).is h23)
    let h27 := Area.sim_Calculus_Code.localize h7.plus
    let h33 := ((Built.sim_Calculus_Code_app.localize h27.plus).call (h8.down h27)).call (h27.here)
    let h41 := (h9.call h6).is (Live.nat 1 h5.plus)
    let h43 := h5.every ((h7.every (h27.every (((h12.down h27).is h33).imp (Live.no h27.plus)))).imp h41)
    refine Live.close (Live.solve (h3.lam ((h5.every h25).and h43)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext t
      induction t with
      | app a b p q => rw [TreeColors.Calculus.size,u,p,q];rfl
      | zero | inc | K | S | iter => symm;apply v;intros;contradiction
    rintro rfl
    exact ⟨@TreeColors.Calculus.size.eq_1,@TreeColors.Calculus.size.eq_2⟩
  decide

theorem Built.sim_Calculus_numeral : Built (@TreeColors.Calculus.numeral) (10000000000) := by
  apply Built.grow
  · let h2 := Area.sim_Calculus_Code.localize (fun _ : Unit => digit 0)
    let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h2
    let h4 := h3.here
    let h9 := Area.nat.localize h3.plus
    let h10 := h9.here
    let h11 := h4.down h9
    let h16 := (Built.sim_Calculus_Code_app.localize h9.plus).call (Built.sim_Calculus_Code_inc.localize h9.plus)
    let h20 := h9.every ((h11.call (h10.succ)).is (h16.call (h11.call h10)))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is (Built.sim_Calculus_Code_zero.localize h3.plus)).and h20)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Calculus.numeral.eq_1,t0]
      | succ m ih => rw [TreeColors.Calculus.numeral.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Calculus.numeral.eq_1,@TreeColors.Calculus.numeral.eq_2⟩
  decide

theorem Built.sim_Calculus_Forward : Built (@TreeColors.Calculus.Forward) (100000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Calculus_Code.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Calculus_Code.localize h1.plus
    let h10 := h1.lam (h3.lam (((Built.sim_Calculus_Step.localize h3.plus).call (h3.here)).call ((h1.here).down h3)))
    exact Live.close h10
  decide

theorem Built.sim_Calculus_Lasts : Built (@TreeColors.Calculus.Lasts) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.sim_Calculus_Code.localize h3.plus
    let h7 := Area.sim_Calculus_Code.localize h5.plus
    let h11 := (h5.here).down h7
    let h16 := (((h1.here).down h3).down h5).down h7
    let h17 := ((Built.upto.localize h7.plus).call ((Built.sim_Calculus_size.localize h7.plus).call h11)).call h16
    let h21 := Built.sim_Calculus_Ty_nat.localize h7.plus
    let h23 := ((Built.sim_Calculus_Ty_fn.localize h7.plus).call h21).call h21
    let h27 := Built.sim_Calculus_Forward.localize h7.plus
    let h30 := ((h3.here).down h5).down h7
    let h35 := (Built.sim_Calculus_numeral.localize h7.plus).call h16
    let h36 := ((Built.sim_Calculus_Code_app.localize h7.plus).call h11).call h35
    let h37 := (((Live.sim_Rewrite_Path (Area.sim_Calculus_Code.localize h7.plus)).call h27).call h30).call h36
    let h40 := h17.and ((((Built.sim_Calculus_Typed.localize h7.plus).call h11).call h23).and (h37.call (h7.here)))
    exact Live.close (h1.lam (h3.lam (h5.any (h7.any h40))))
  decide

theorem Built.sim_Calculus_run : Built (@TreeColors.Calculus.run) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := h1.lam ((Built.peak.localize h1.plus).call ((Built.sim_Calculus_Lasts.localize h1.plus).call (h1.here)))
    exact Live.close h7
  decide

theorem Built.sim_sixteenthEntry : Built (@TreeColors.sixteenthEntry) (10000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fifteenthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Calculus_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory16 : 2^TreeColors.sixteenthEntry < capacitor :=
  affordable Built.sim_sixteenthEntry (q:=124) (by decide) (by decide)

end
end Kinetic
