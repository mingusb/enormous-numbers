import KineticHydras

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Rewrite_State

def encode : TreeColors.Rewrite.State → Signal
  | .start x0 x1 => pair (digit 0) (pair (send x0) (pair (send x1) (digit 0)))
  | .run x0 x1 x2 x3 => pair (digit 1) (pair (send x0) (pair (send x1) (pair (send x2) (pair (send x3) (digit 0)))))
  | .mult x0 x1 x2 x3 x4 => pair (digit 2) (pair (send x0) (pair (send x1) (pair (send x2) (pair (send x3) (pair (send x4) (digit 0))))))
  | .plus x0 x1 x2 x3 x4 x5 => pair (digit 3) (pair (send x0) (pair (send x1) (pair (send x2) (pair (send x3) (pair (send x4) (pair (send x5) (digit 0)))))))
  | .drain x0 => pair (digit 4) (pair (send x0) (digit 0))

theorem unstamp {lft rgt : TreeColors.Rewrite.State} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | start x0 x1 =>
    cases rgt with
    | start x0b x1b =>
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
  | run x0 x1 x2 x3 =>
    cases rgt with
    | run x0b x1b x2b x3b =>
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
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | mult x0 x1 x2 x3 x4 =>
    cases rgt with
    | mult x0b x1b x2b x3b x4b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h3 : x3 = x3b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h4 : x4 = x4b := Code.exact (pairEq.mp q).1
      rw [h0, h1, h2, h3, h4]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | plus x0 x1 x2 x3 x4 x5 =>
    cases rgt with
    | plus x0b x1b x2b x3b x4b x5b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h3 : x3 = x3b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h4 : x4 = x4b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h5 : x5 = x5b := Code.exact (pairEq.mp q).1
      rw [h0, h1, h2, h3, h4, h5]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | drain x0 =>
    cases rgt with
    | drain x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Rewrite.State := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0 x1, has (field Nat) x0 → has (field Nat) x1 → has w (pair (digit 0) (pair x0 (pair x1 (digit 0))))) ∧
  (∀ x0 x1 x2 x3, has (field Nat) x0 → has (field Nat) x1 → has (field (List Nat)) x2 → has (field Nat) x3 → has w (pair (digit 1) (pair x0 (pair x1 (pair x2 (pair x3 (digit 0))))))) ∧
  (∀ x0 x1 x2 x3 x4, has (field Nat) x0 → has (field Nat) x1 → has (field Nat) x2 → has (field (List Nat)) x3 → has (field Nat) x4 → has w (pair (digit 2) (pair x0 (pair x1 (pair x2 (pair x3 (pair x4 (digit 0)))))))) ∧
  (∀ x0 x1 x2 x3 x4 x5, has (field Nat) x0 → has (field Nat) x1 → has (field Nat) x2 → has (field Nat) x3 → has (field (List Nat)) x4 → has (field Nat) x5 → has w (pair (digit 3) (pair x0 (pair x1 (pair x2 (pair x3 (pair x4 (pair x5 (digit 0))))))))) ∧
  (∀ x0, has (field Nat) x0 → has w (pair (digit 4) (pair x0 (digit 0))))

theorem correct : stable (field TreeColors.Rewrite.State) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=Nat) h1
    exact sent (TreeColors.Rewrite.State.start x0b x1b)
  · intro x0 x1 x2 x3 h0 h1 h2 h3
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=Nat) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=(List Nat)) h2
    obtain ⟨x3b,rfl⟩ := getField (α:=Nat) h3
    exact sent (TreeColors.Rewrite.State.run x0b x1b x2b x3b)
  · intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=Nat) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=Nat) h2
    obtain ⟨x3b,rfl⟩ := getField (α:=(List Nat)) h3
    obtain ⟨x4b,rfl⟩ := getField (α:=Nat) h4
    exact sent (TreeColors.Rewrite.State.mult x0b x1b x2b x3b x4b)
  · intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=Nat) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=Nat) h2
    obtain ⟨x3b,rfl⟩ := getField (α:=Nat) h3
    obtain ⟨x4b,rfl⟩ := getField (α:=(List Nat)) h4
    obtain ⟨x5b,rfl⟩ := getField (α:=Nat) h5
    exact sent (TreeColors.Rewrite.State.plus x0b x1b x2b x3b x4b x5b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (TreeColors.Rewrite.State.drain x0b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Rewrite.State, has w (send val) := by
  rintro w ⟨p0,p1,p2,p3,p4⟩ val
  induction val with
  | start x0 x1 => exact p0 _ _ (sent x0) (sent x1)
  | run x0 x1 x2 x3 => exact p1 _ _ _ _ (sent x0) (sent x1) (sent x2) (sent x3)
  | mult x0 x1 x2 x3 x4 => exact p2 _ _ _ _ _ (sent x0) (sent x1) (sent x2) (sent x3) (sent x4)
  | plus x0 x1 x2 x3 x4 x5 => exact p3 _ _ _ _ _ _ (sent x0) (sent x1) (sent x2) (sent x3) (sent x4) (sent x5)
  | drain x0 => exact p4 _ (sent x0)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h2 := (Trace.source (fun s : Signal => s)).relay
    let h3 := Trace.input (fun s : Signal => s)
    let h4 := h2.relay
    let h5 := h3.relay
    let h6 := Trace.input (extend (fun s : Signal => s))
    let h9 := h5.pair (h6.pair (Trace.zero (extend (extend (fun s : Signal => s)))))
    let h12 := (Area.nat.trace (extend (extend (fun s : Signal => s)))).inside h6
    let h14 := (Area.nat.trace (extend (extend (fun s : Signal => s)))).inside h5
    let h15 := h14.ifThen (h12.ifThen (h4.inside ((Trace.digit 0 (extend (extend (fun s : Signal => s)))).pair h9)))
    let h22 := (h4.relay).relay
    let h23 := (h5.relay).relay
    let h24 := (h6.relay).relay
    let h25 := (Trace.input (extend (extend (fun s : Signal => s)))).relay
    let h26 := Trace.input (extend (extend (extend (fun s : Signal => s))))
    let h30 := h24.pair (h25.pair (h26.pair (Trace.zero (extend (extend (extend (extend (fun s : Signal => s))))))))
    let h32 := (Trace.digit 1 (extend (extend (extend (extend (fun s : Signal => s)))))).pair (h23.pair h30)
    let h34 := (Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h26
    let h36 := ((Area.list Area.nat).trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h25
    let h38 := (Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h24
    let h40 := (Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h23
    let h43 := ((h40.ifThen (h38.ifThen (h36.ifThen (h34.ifThen (h22.inside h32))))).forallWire).forallWire
    let h46 := h22.relay
    let h47 := h23.relay
    let h48 := h24.relay
    let h49 := h25.relay
    let h50 := h26.relay
    let h51 := Trace.input (extend (extend (extend (extend (fun s : Signal => s)))))
    let h54 := h50.pair (h51.pair (Trace.zero (extend (extend (extend (extend (extend (fun s : Signal => s))))))))
    let h57 := h47.pair (h48.pair (h49.pair h54))
    let h58 := (Trace.digit 2 (extend (extend (extend (extend (extend (fun s : Signal => s))))))).pair h57
    let h60 := (Area.nat.trace (extend (extend (extend (extend (extend (fun s : Signal => s))))))).inside h51
    let h62 := ((Area.list Area.nat).trace (extend (extend (extend (extend (extend (fun s : Signal => s))))))).inside h50
    let h64 := (Area.nat.trace (extend (extend (extend (extend (extend (fun s : Signal => s))))))).inside h49
    let h66 := (Area.nat.trace (extend (extend (extend (extend (extend (fun s : Signal => s))))))).inside h48
    let h68 := (Area.nat.trace (extend (extend (extend (extend (extend (fun s : Signal => s))))))).inside h47
    let h70 := (h68.ifThen (h66.ifThen (h64.ifThen (h62.ifThen (h60.ifThen (h46.inside h58)))))).forallWire
    let h76 := h47.relay
    let h77 := h48.relay
    let h78 := h49.relay
    let h79 := h50.relay
    let h80 := h51.relay
    let h81 := Trace.input (extend (extend (extend (extend (extend (fun s : Signal => s))))))
    let h83 := h81.pair (Trace.zero (extend (extend (extend (extend (extend (extend (fun s : Signal => s))))))))
    let h88 := h76.pair (h77.pair (h78.pair (h79.pair (h80.pair h83))))
    let h89 := (Trace.digit 3 (extend (extend (extend (extend (extend (extend (fun s : Signal => s)))))))).pair h88
    let h91 := (Area.nat.trace (extend (extend (extend (extend (extend (extend (fun s : Signal => s)))))))).inside h81
    let h93 := ((Area.list Area.nat).trace (extend (extend (extend (extend (extend (extend (fun s : Signal => s)))))))).inside h80
    let h95 := (Area.nat.trace (extend (extend (extend (extend (extend (extend (fun s : Signal => s)))))))).inside h79
    let h97 := (Area.nat.trace (extend (extend (extend (extend (extend (extend (fun s : Signal => s)))))))).inside h78
    let h99 := (Area.nat.trace (extend (extend (extend (extend (extend (extend (fun s : Signal => s)))))))).inside h77
    let h101 := (Area.nat.trace (extend (extend (extend (extend (extend (extend (fun s : Signal => s)))))))).inside h76
    let h102 := h101.ifThen (h99.ifThen (h97.ifThen (h95.ifThen (h93.ifThen (h91.ifThen ((h46.relay).inside h89))))))
    let h110 := h3.pair (Trace.zero (extend (fun s : Signal => s)))
    let h113 := (Area.nat.trace (extend (fun s : Signal => s))).inside h3
    let h115 := (h113.ifThen (h2.inside ((Trace.digit 4 (extend (fun s : Signal => s))).pair h110))).forallWire
    let h116 := ((((((h102.forallWire).forallWire).forallWire).forallWire).forallWire).forallWire).both h115
    let h118 := ((h43.forallWire).forallWire).both (((((h70.forallWire).forallWire).forallWire).forallWire).both h116)
    exact (((h15.forallWire).forallWire).both h118)
  decide

end Paint_Rewrite_State

theorem Area.sim_Rewrite_State : Area TreeColors.Rewrite.State 20000 :=
  Area.closure Paint_Rewrite_State.correct Paint_Rewrite_State.covered Paint_Rewrite_State.check

theorem Built.sim_Rewrite_State_start : Built TreeColors.Rewrite.State.start 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    exact (Trace.digit 0 _).pair (((Routed.var _ Nat).wk Nat).trace.pair ((Routed.var _ Nat).trace.pair (Trace.zero _)))
  decide

theorem Built.sim_Rewrite_State_run : Built TreeColors.Rewrite.State.run 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs (Area.list Area.nat)
    apply Routed.abs Area.nat
    exact (Trace.digit 1 _).pair (((((Routed.var _ Nat).wk Nat).wk (List Nat)).wk Nat).trace.pair ((((Routed.var _ Nat).wk (List Nat)).wk Nat).trace.pair (((Routed.var _ (List Nat)).wk Nat).trace.pair ((Routed.var _ Nat).trace.pair (Trace.zero _)))))
  decide

theorem Built.sim_Rewrite_State_mult : Built TreeColors.Rewrite.State.mult 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs (Area.list Area.nat)
    apply Routed.abs Area.nat
    exact (Trace.digit 2 _).pair ((((((Routed.var _ Nat).wk Nat).wk Nat).wk (List Nat)).wk Nat).trace.pair (((((Routed.var _ Nat).wk Nat).wk (List Nat)).wk Nat).trace.pair ((((Routed.var _ Nat).wk (List Nat)).wk Nat).trace.pair (((Routed.var _ (List Nat)).wk Nat).trace.pair ((Routed.var _ Nat).trace.pair (Trace.zero _))))))
  decide

theorem Built.sim_Rewrite_State_plus : Built TreeColors.Rewrite.State.plus 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs (Area.list Area.nat)
    apply Routed.abs Area.nat
    exact (Trace.digit 3 _).pair (((((((Routed.var _ Nat).wk Nat).wk Nat).wk Nat).wk (List Nat)).wk Nat).trace.pair ((((((Routed.var _ Nat).wk Nat).wk Nat).wk (List Nat)).wk Nat).trace.pair (((((Routed.var _ Nat).wk Nat).wk (List Nat)).wk Nat).trace.pair ((((Routed.var _ Nat).wk (List Nat)).wk Nat).trace.pair (((Routed.var _ (List Nat)).wk Nat).trace.pair ((Routed.var _ Nat).trace.pair (Trace.zero _)))))))
  decide

theorem Built.sim_Rewrite_State_drain : Built TreeColors.Rewrite.State.drain 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 4 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide

theorem Live.sim_Rewrite_Path {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Rewrite.Path (A i)) (100000*u0 + 100000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h5 := Area.nat.localize h3.plus
    let h8 := (zA.down h3).down h5
    let h10 := h8.down h8
    let h13 := h10.down h10
    let h17 := (Area.nat.localize h10.plus).arr (h13.arr (h13.arr (Area.prop.localize h10.plus)))
    let h18 := h17.here
    let h19 := h13.down h17
    let h20 := h19.here
    let h27 := Area.nat.localize h17.plus
    let h29 := h19.down h27
    let h31 := h29.down h29
    let h33 := h31.down h31
    let h34 := h33.here
    let h42 := ((((((((h3.here).down h5).down h8).down h10).down h17).down h27).down h29).down h31).down h33
    let h44 := ((h29.here).down h31).down h33
    let h46 := (h31.here).down h33
    let h51 := (((h18.down h27).down h29).down h31).down h33
    let h54 := (((h27.here).down h29).down h31).down h33
    let h64 := ((h51.call (((Built.add.localize h33.plus).call h54).call (Live.nat 1 h33.plus))).call h44).call h34
    let h68 := h31.every (h33.every (((h42.call h44).call h46).imp ((((h51.call h54).call h46).call h34).imp h64)))
    let h78 := (h10.here).down h17
    let h79 := ((h18.call ((((h5.here).down h8).down h10).down h17)).call (((h8.here).down h10).down h17)).call h78
    let h80 := (h27.every (h29.every h68)).imp h79
    let h82 := h17.every ((h19.every ((((h18.down h19).call (Live.nat 0 h19.plus)).call h20).call h20)).imp h80)
    refine Live.congr (h3.lam (h5.lam (h8.lam (h10.lam h82)))) ?_
    intro i
    funext b1 b2 b3 b4
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Rewrite.Path (A i) b1) (@TreeColors.Rewrite.Path.stay (A i) b1)
        (@TreeColors.Rewrite.Path.via (A i) b1)
    intro m r h0 h1
    induction m with
    | @stay x0 => exact h0 x0
    | @via x0 x1 x2 x3 x4 _x5 ih0 => exact h1 x0 x1 x2 x3 x4 ih0
  omega

theorem Live.sim_Rewrite_Both {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Rewrite.Both (A i)) (10000*u0 + 10000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h5 := zA.down h3
    let h7 := h5.down h5
    let h8 := h7.here
    let h10 := ((h3.here).down h5).down h7
    let h11 := (h5.here).down h7
    exact (h3.lam (h5.lam (h7.lam (((h10.call h11).call h8).or ((h10.call h8).call h11)))))
  omega

theorem Live.sim_Rewrite_distance {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Rewrite.distance (A i)) (1000000*u0 + 1000000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h5 := zA.down h3
    let h7 := h5.down h5
    let h10 := Area.nat.localize h7.plus
    let h13 := (h7.down h7).down h10
    let h19 := (Live.sim_Rewrite_Both h13).call ((((h3.here).down h5).down h7).down h10)
    let h25 := (h7.here).down h10
    let h26 := ((((Live.sim_Rewrite_Path h13).call h19).call (h10.here)).call (((h5.here).down h7).down h10)).call h25
    exact (h3.lam (h5.lam (h7.lam ((Built.mini.localize h7.plus).call (h10.lam h26)))))
  omega

theorem Built.sim_Rewrite_Rule : Built (@TreeColors.Rewrite.Rule) (10000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Rewrite_State.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Rewrite_State.localize h1.plus
    let h5 := Area.sim_Rewrite_State.localize h3.plus
    let h8 := h5.arr (h5.arr (Area.prop.localize h3.plus))
    let h9 := h8.here
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h12 := h9.down h10
    let h17 := h12.call (((Built.sim_Rewrite_State_start.localize h10.plus).call h11).call (Live.nat 0 h10.plus))
    let h18 := Built.sim_Rewrite_State_drain.localize h10.plus
    let h19 := h18.call h11
    let h22 := Area.nat.localize h10.plus
    let h23 := h22.here
    let h24 := h12.down h22
    let h26 := Built.add.localize h22.plus
    let h27 := h11.down h22
    let h30 := (h26.call h27).call (Live.nat 2 h22.plus)
    let h34 := (h26.call h23).call (Live.nat 1 h22.plus)
    let h40 := Area.nat.localize h22.plus
    let h44 := ((Live.cons h40).call h27).call (Live.nil h40)
    let h46 := ((((Built.sim_Rewrite_State_run.localize h22.plus).call h30).call h30).call h44).call h23
    let h48 := h22.every ((h24.call (((Built.sim_Rewrite_State_start.localize h22.plus).call h30).call h34)).call h46)
    let h50 := h40.here
    let h51 := h24.down h40
    let h53 := h27.down h40
    let h55 := h23.down h40
    let h57 := Area.nat.localize h40.plus
    let h60 := ((((Built.sim_Rewrite_State_run.localize h40.plus).call h53).call h55).call (Live.nil h57)).call h50
    let h66 := h40.every ((h51.call h60).call (((Built.sim_Rewrite_State_start.localize h40.plus).call h55).call h50))
    let h69 := h40.list
    let h71 := Area.nat.localize h69.plus
    let h72 := h71.here
    let h74 := (h24.down h69).down h71
    let h77 := (h27.down h69).down h71
    let h78 := (Built.sim_Rewrite_State_run.localize h71.plus).call h77
    let h80 := (h23.down h69).down h71
    let h81 := h78.call h80
    let h83 := Live.cons (Area.nat.localize h71.plus)
    let h84 := Live.nat 0 h71.plus
    let h86 := (h69.here).down h71
    let h92 := (Built.sim_Rewrite_State_mult.localize h71.plus).call h77
    let h96 := (((h92.call h80).call h84).call h86).call h72
    let h100 := h22.every (h69.every (h71.every ((h74.call ((h81.call ((h83.call h84).call h86)).call h72)).call h96)))
    let h105 := Live.nat 1 h71.plus
    let h109 := (h78.call h84).call ((h83.call (((Built.add.localize h71.plus).call h80).call h105)).call h86)
    let h117 := h69.every (h71.every ((h74.call (h109.call h72)).call (((h78.call h105).call h86).call h72)))
    let h120 := h57.list
    let h122 := Area.nat.localize h120.plus
    let h123 := h122.here
    let h125 := (h51.down h120).down h122
    let h128 := (h53.down h120).down h122
    let h129 := (Built.sim_Rewrite_State_run.localize h122.plus).call h128
    let h130 := Built.add.localize h122.plus
    let h132 := (h55.down h120).down h122
    let h134 := Live.nat 1 h122.plus
    let h135 := (h130.call h132).call h134
    let h138 := Live.cons (Area.nat.localize h122.plus)
    let h140 := (h50.down h120).down h122
    let h143 := h138.call ((h130.call h140).call h134)
    let h144 := (h120.here).down h122
    let h154 := ((h129.call h132).call (h143.call ((h138.call h140).call h144))).call h123
    let h157 := h120.every (h122.every ((h125.call (((h129.call h135).call (h143.call h144)).call h123)).call h154))
    let h169 := h71.every ((h74.call ((((h92.call h84).call h80).call h86).call h72)).call ((h81.call h86).call h72))
    let h174 := (Built.sim_Rewrite_State_mult.localize h122.plus).call h128
    let h183 := (((Built.sim_Rewrite_State_plus.localize h122.plus).call h128).call h132).call h140
    let h186 := ((h183.call h128).call h144).call h123
    let h189 := h120.every (h122.every ((h125.call ((((h174.call h135).call h140).call h144).call h123)).call h186))
    let h201 := (((h174.call h132).call h140).call h144).call h123
    let h203 := h122.every ((h125.call (((h183.call (Live.nat 0 h122.plus)).call h144).call h123)).call h201)
    let h210 := (Area.nat.localize h57.plus).list
    let h212 := Area.nat.localize h210.plus
    let h213 := h212.here
    let h221 := (Built.sim_Rewrite_State_plus.localize h212.plus).call (((h53.down h57).down h210).down h212)
    let h225 := h221.call (((h55.down h57).down h210).down h212)
    let h228 := ((h50.down h57).down h210).down h212
    let h230 := Built.add.localize h212.plus
    let h232 := ((h57.here).down h210).down h212
    let h234 := Live.nat 1 h212.plus
    let h237 := (h210.here).down h212
    let h239 := (((h225.call h228).call ((h230.call h232).call h234)).call h237).call h213
    let h246 := (((h225.call ((h230.call h228).call h234)).call h232).call h237).call h213
    let h250 := h57.every (h210.every (h212.every (((((h51.down h57).down h210).down h212).call h239).call h246)))
    let h260 := (h12.call (h18.call (((Built.add.localize h10.plus).call h11).call (Live.nat 1 h10.plus)))).call h19
    let h267 := (h10.every h260).imp ((h9.call (((h1.here).down h3).down h8)).call ((h3.here).down h8))
    let h268 := (h10.every (h22.every (h40.every h250))).imp h267
    let h269 := (h10.every (h22.every (h40.every (h120.every h203)))).imp h268
    let h271 := (h10.every (h22.every (h69.every h169))).imp ((h10.every (h22.every (h40.every h189))).imp h269)
    let h273 := (h10.every (h22.every h117)).imp ((h10.every (h22.every (h40.every h157))).imp h271)
    let h276 := (h10.every h48).imp ((h10.every (h22.every h66)).imp ((h10.every h100).imp h273))
    refine Live.close (Live.congr (h1.lam (h3.lam (h8.every ((h10.every (h17.call h19)).imp h276)))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Rewrite.Rule) (@TreeColors.Rewrite.Rule.finish) (@TreeColors.Rewrite.Rule.launch)
        (@TreeColors.Rewrite.Rule.result) (@TreeColors.Rewrite.Rule.base) (@TreeColors.Rewrite.Rule.one)
        (@TreeColors.Rewrite.Rule.expand) (@TreeColors.Rewrite.Rule.product) (@TreeColors.Rewrite.Rule.group)
        (@TreeColors.Rewrite.Rule.sum) (@TreeColors.Rewrite.Rule.unit) (@TreeColors.Rewrite.Rule.erase)
    intro m r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    induction m with
    | @finish x0 => exact h0 x0
    | @launch x0 x1 => exact h1 x0 x1
    | @result x0 x1 x2 => exact h2 x0 x1 x2
    | @base x0 x1 x2 x3 => exact h3 x0 x1 x2 x3
    | @one x0 x1 x2 x3 => exact h4 x0 x1 x2 x3
    | @expand x0 x1 x2 x3 x4 => exact h5 x0 x1 x2 x3 x4
    | @product x0 x1 x2 x3 => exact h6 x0 x1 x2 x3
    | @group x0 x1 x2 x3 x4 => exact h7 x0 x1 x2 x3 x4
    | @sum x0 x1 x2 x3 x4 => exact h8 x0 x1 x2 x3 x4
    | @unit x0 x1 x2 x3 x4 x5 => exact h9 x0 x1 x2 x3 x4 x5
    | @erase x0 => exact h10 x0
  decide

theorem Built.sim_Rewrite_proofLength : Built (@TreeColors.Rewrite.proofLength) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := Built.sim_Rewrite_Rule.localize h1.plus
    let h9 := ((Built.sim_Rewrite_State_start.localize h1.plus).call h2).call h2
    let h13 := (Built.sim_Rewrite_State_drain.localize h1.plus).call (Live.nat 0 h1.plus)
    let h14 := (((Live.sim_Rewrite_distance (Area.sim_Rewrite_State.localize h1.plus)).call h5).call h9).call h13
    exact Live.close (h1.lam h14)
  decide

theorem Built.sim_eleventhEntry : Built (@TreeColors.eleventhEntry) (1000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_tenthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Rewrite_proofLength.localize (fun _ : Unit => digit 0)).call h2)
  decide

end
end Kinetic
