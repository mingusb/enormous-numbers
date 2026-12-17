import KineticCalculus

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Reactor_Mark

def encode : TreeColors.Reactor.Mark → Signal
  | .idle x0 x1 x2 => pair (digit 0) (pair (send x0) (pair (send x1) (pair (send x2) (digit 0))))
  | .hot x0 x1 x2 x3 => pair (digit 1) (pair (send x0) (pair (send x1) (pair (send x2) (pair (send x3) (digit 0)))))
  | .cold x0 x1 x2 => pair (digit 2) (pair (send x0) (pair (send x1) (pair (send x2) (digit 0))))

theorem unstamp {lft rgt : TreeColors.Reactor.Mark} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | idle x0 x1 x2 =>
    cases rgt with
    | idle x0b x1b x2b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := Code.exact (pairEq.mp q).1
      rw [h0, h1, h2]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | hot x0 x1 x2 x3 =>
    cases rgt with
    | hot x0b x1b x2b x3b =>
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
  | cold x0 x1 x2 =>
    cases rgt with
    | cold x0b x1b x2b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := Code.exact (pairEq.mp q).1
      rw [h0, h1, h2]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Reactor.Mark := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0 x1 x2, has (field Nat) x0 → has (field Nat) x1 → has (field TreeColors.Rate) x2 → has w (pair (digit 0) (pair x0 (pair x1 (pair x2 (digit 0)))))) ∧
  (∀ x0 x1 x2 x3, has (field Nat) x0 → has (field Nat) x1 → has (field Nat) x2 → has (field TreeColors.Rate) x3 → has w (pair (digit 1) (pair x0 (pair x1 (pair x2 (pair x3 (digit 0))))))) ∧
  (∀ x0 x1 x2, has (field Nat) x0 → has (field Nat) x1 → has (field TreeColors.Rate) x2 → has w (pair (digit 2) (pair x0 (pair x1 (pair x2 (digit 0))))))

theorem correct : stable (field TreeColors.Reactor.Mark) := by
  refine ⟨?_,?_,?_⟩
  · intro x0 x1 x2 h0 h1 h2
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=Nat) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Rate) h2
    exact sent (TreeColors.Reactor.Mark.idle x0b x1b x2b)
  · intro x0 x1 x2 x3 h0 h1 h2 h3
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=Nat) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=Nat) h2
    obtain ⟨x3b,rfl⟩ := getField (α:=TreeColors.Rate) h3
    exact sent (TreeColors.Reactor.Mark.hot x0b x1b x2b x3b)
  · intro x0 x1 x2 h0 h1 h2
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=Nat) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Rate) h2
    exact sent (TreeColors.Reactor.Mark.cold x0b x1b x2b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Reactor.Mark, has w (send val) := by
  rintro w ⟨p0,p1,p2⟩ val
  induction val with
  | idle x0 x1 x2 => exact p0 _ _ _ (sent x0) (sent x1) (sent x2)
  | hot x0 x1 x2 x3 => exact p1 _ _ _ _ (sent x0) (sent x1) (sent x2) (sent x3)
  | cold x0 x1 x2 => exact p2 _ _ _ (sent x0) (sent x1) (sent x2)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h7 := (((Trace.source (fun s : Signal => s)).relay).relay).relay
    let h8 := ((Trace.input (fun s : Signal => s)).relay).relay
    let h9 := (Trace.input (extend (fun s : Signal => s))).relay
    let h10 := Trace.input (extend (extend (fun s : Signal => s)))
    let h14 := h8.pair (h9.pair (h10.pair (Trace.zero (extend (extend (extend (fun s : Signal => s)))))))
    let h17 := ((Area.nat.arr Area.nat).trace (extend (extend (extend (fun s : Signal => s))))).inside h10
    let h18 := h17.ifThen (h7.inside ((Trace.digit 0 (extend (extend (extend (fun s : Signal => s))))).pair h14))
    let h19 := (Area.nat.trace (extend (extend (extend (fun s : Signal => s))))).inside h9
    let h21 := (Area.nat.trace (extend (extend (extend (fun s : Signal => s))))).inside h8
    let h27 := h8.relay
    let h28 := h9.relay
    let h29 := h10.relay
    let h30 := Trace.input (extend (extend (extend (fun s : Signal => s))))
    let h34 := h28.pair (h29.pair (h30.pair (Trace.zero (extend (extend (extend (extend (fun s : Signal => s))))))))
    let h36 := (Trace.digit 1 (extend (extend (extend (extend (fun s : Signal => s)))))).pair (h27.pair h34)
    let h38 := ((Area.nat.arr Area.nat).trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h30
    let h40 := (Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h29
    let h42 := (Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h28
    let h44 := (Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h27
    let h47 := ((h44.ifThen (h42.ifThen (h40.ifThen (h38.ifThen ((h7.relay).inside h36))))).forallWire).forallWire
    let h52 := h17.ifThen (h7.inside ((Trace.digit 2 (extend (extend (extend (fun s : Signal => s))))).pair h14))
    let h58 := ((h47.forallWire).forallWire).both ((((h21.ifThen (h19.ifThen h52)).forallWire).forallWire).forallWire)
    exact (((((h21.ifThen (h19.ifThen h18)).forallWire).forallWire).forallWire).both h58)
  decide

end Paint_Reactor_Mark

theorem Area.sim_Reactor_Mark : Area TreeColors.Reactor.Mark 20000 :=
  Area.closure Paint_Reactor_Mark.correct Paint_Reactor_Mark.covered Paint_Reactor_Mark.check

theorem Built.sim_Reactor_Mark_idle : Built TreeColors.Reactor.Mark.idle 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs (Area.nat.arr Area.nat)
    exact (Trace.digit 0 _).pair ((((Routed.var _ Nat).wk Nat).wk TreeColors.Rate).trace.pair (((Routed.var _ Nat).wk TreeColors.Rate).trace.pair ((Routed.var _ TreeColors.Rate).trace.pair (Trace.zero _))))
  decide

theorem Built.sim_Reactor_Mark_hot : Built TreeColors.Reactor.Mark.hot 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs (Area.nat.arr Area.nat)
    exact (Trace.digit 1 _).pair (((((Routed.var _ Nat).wk Nat).wk Nat).wk TreeColors.Rate).trace.pair ((((Routed.var _ Nat).wk Nat).wk TreeColors.Rate).trace.pair (((Routed.var _ Nat).wk TreeColors.Rate).trace.pair ((Routed.var _ TreeColors.Rate).trace.pair (Trace.zero _)))))
  decide

theorem Built.sim_Reactor_Mark_cold : Built TreeColors.Reactor.Mark.cold 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs (Area.nat.arr Area.nat)
    exact (Trace.digit 2 _).pair ((((Routed.var _ Nat).wk Nat).wk TreeColors.Rate).trace.pair (((Routed.var _ Nat).wk TreeColors.Rate).trace.pair ((Routed.var _ TreeColors.Rate).trace.pair (Trace.zero _))))
  decide

theorem Live.sim_Census_Seen {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Census.Seen (A i)) (100000000*u0 + 100000000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h5 := zA.down h3
    let h7 := h5.down h5
    let h9 := Area.nat.localize h7.plus
    let h17 := (Live.sim_Rewrite_Path ((h7.down h7).down h9)).call ((((h3.here).down h5).down h7).down h9)
    let h25 := h7.lam (h9.any (((h17.call (h9.here)).call (((h5.here).down h7).down h9)).call ((h7.here).down h9)))
    exact (h3.lam (h5.lam h25))
  omega

theorem Live.sim_Census_Covers {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Census.Covers (A i)) (1000000000*u0 + 1000000000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h5 := zA.down h3
    let h7 := h5.down h5
    let h8 := h7.list
    let h10 := h7.down h8
    let h11 := h10.here
    let h12 := h10.down h10
    let h19 := ((h5.here).down h8).down h10
    let h21 := (((Live.sim_Census_Seen h12).call ((((h3.here).down h5).down h8).down h10)).call h19).call h11
    exact (h3.lam (h5.lam (h8.lam (h10.every (h21.imp (((Live.mem h12).call ((h8.here).down h10)).call h11))))))
  omega

theorem Live.sim_Census_count {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Census.count (A i)) (10000000000*u0 + 10000000000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h5 := zA.down h3
    let h8 := Area.nat.localize h5.plus
    let h11 := (h5.down h5).down h8
    let h12 := h11.list
    let h13 := h12.here
    let h14 := h11.down h12
    let h21 := ((h5.here).down h8).down h12
    let h23 := (((Live.sim_Census_Covers h14).call ((((h3.here).down h5).down h8).down h12)).call h21).call h13
    let h30 := h8.lam (h12.any (h23.and (((Live.length h14).call h13).is ((h8.here).down h12))))
    exact (h3.lam (h5.lam ((Built.mini.localize h5.plus).call h30)))
  omega

theorem Built.sim_Reactor_put : Built (@TreeColors.Reactor.put) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.arr h3
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h13 := ((h4.here).down h6).call h7
    let h16 := ((Built.add.localize h6.plus).call h13).call (Live.nat 1 h6.plus)
    exact Live.close (h1.lam (h4.lam (h6.lam ((h7.is (((h1.here).down h4).down h6)).ite h16 h13))))
  decide

theorem Built.sim_Reactor_noneLeft : Built (@TreeColors.Reactor.noneLeft) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    exact Live.close (h1.lam (Live.nat 0 h1.plus))
  decide

theorem Built.sim_Reactor_start : Built (@TreeColors.Reactor.start) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h10 := ((Built.sim_Reactor_put.localize h1.plus).call h2).call (Built.sim_Reactor_noneLeft.localize h1.plus)
    let h12 := h1.lam ((((Built.sim_Reactor_Mark_idle.localize h1.plus).call h2).call (Live.nat 0 h1.plus)).call h10)
    exact Live.close h12
  decide

theorem Built.sim_Reactor_React : Built (@TreeColors.Reactor.React) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Reactor_Mark.localize h1.plus
    let h5 := Area.sim_Reactor_Mark.localize h3.plus
    let h7 := Area.sim_Reactor_Mark.localize h5.plus
    let h10 := h7.arr (h7.arr (Area.prop.localize h5.plus))
    let h11 := h10.here
    let h12 := Area.nat.localize h10.plus
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.here
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.arr h16
    let h18 := h17.here
    let h20 := (h11.down h12).down h14
    let h21 := h20.down h17
    let h22 := Built.sim_Reactor_Mark_idle.localize h17.plus
    let h23 := (h12.here).down h14
    let h24 := h23.down h17
    let h26 := h15.down h17
    let h27 := (h22.call h24).call h26
    let h33 := h21.call (h27.call (((Built.sim_Reactor_put.localize h17.plus).call (Live.nat 0 h17.plus)).call h18))
    let h34 := Built.add.localize h17.plus
    let h36 := Live.nat 1 h17.plus
    let h37 := (h34.call h24).call h36
    let h46 := Area.nat.localize h16.plus
    let h47 := h46.arr h46
    let h48 := h47.here
    let h51 := (h23.down h16).down h47
    let h59 := (((((((h1.here).down h3).down h5).down h10).down h12).down h14).down h16).down h47
    let h62 := (h20.down h16).down h47
    let h65 := (h15.down h16).down h47
    let h67 := (h16.here).down h47
    let h69 := Built.sim_Reactor_put.localize h47.plus
    let h70 := Built.add.localize h47.plus
    let h72 := Live.nat 1 h47.plus
    let h75 := (h69.call ((h70.call h51).call h72)).call h48
    let h79 := (Built.sim_Reactor_Mark_hot.localize h47.plus).call h51
    let h80 := h79.call h65
    let h82 := (h80.call h67).call h48
    let h83 := (h62.call ((((Built.sim_Reactor_Mark_idle.localize h47.plus).call h65).call h67).call h75)).call h82
    let h87 := h14.every (h16.every (h47.every ((((Built.less.localize h47.plus).call h51).call h59).imp h83)))
    let h99 := (h69.call h51).call h48
    let h100 := (h80.call ((h70.call h67).call h72)).call h99
    let h102 := h47.every ((h62.call (((h79.call ((h70.call h65).call h72)).call h67).call h48)).call h100)
    let h111 := (h62.call h82).call ((((Built.sim_Reactor_Mark_cold.localize h47.plus).call h65).call h67).call h99)
    let h116 := Built.sim_Reactor_Mark_cold.localize h17.plus
    let h117 := h116.call h24
    let h126 := (h21.call ((h117.call ((h34.call h26).call h36)).call h18)).call (((h116.call h37).call h26).call h18)
    let h137 := h12.every (h14.every (h17.every ((h21.call ((h117.call h26).call h18)).call (h27.call h18))))
    let h143 := h137.imp ((h11.call (((h3.here).down h5).down h10)).call ((h5.here).down h10))
    let h144 := (h12.every (h14.every (h17.every h126))).imp h143
    let h145 := (h12.every (h14.every (h16.every (h47.every h111)))).imp h144
    let h147 := (h12.every h87).imp ((h12.every (h14.every (h16.every h102))).imp h145)
    let h148 := (h12.every (h14.every (h17.every (h33.call (((h22.call h37).call h26).call h18))))).imp h147
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.lam (h10.every h148)))) ?_)
    intro _
    funext b0 b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Reactor.React b0) (@TreeColors.Reactor.React.release b0)
        (@TreeColors.Reactor.React.activate b0) (@TreeColors.Reactor.React.transfer b0)
        (@TreeColors.Reactor.React.switch b0) (@TreeColors.Reactor.React.returnOne b0)
        (@TreeColors.Reactor.React.reset b0)
    intro m r h0 h1 h2 h3 h4 h5
    induction m with
    | @release x0 x1 x2 => exact h0 x0 x1 x2
    | @activate x0 x1 x2 x3 x4 => exact h1 x0 x1 x2 x3 x4
    | @transfer x0 x1 x2 x3 => exact h2 x0 x1 x2 x3
    | @switch x0 x1 x2 x3 => exact h3 x0 x1 x2 x3
    | @returnOne x0 x1 x2 => exact h4 x0 x1 x2
    | @reset x0 x1 x2 => exact h5 x0 x1 x2
  decide

theorem Built.sim_Reactor_total : Built (@TreeColors.Reactor.total) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h6 := (Built.sim_Reactor_React.localize h1.plus).call h2
    let h9 := (Built.sim_Reactor_start.localize h1.plus).call h2
    exact Live.close (h1.lam (((Live.sim_Census_count (Area.sim_Reactor_Mark.localize h1.plus)).call h6).call h9))
  decide

theorem Built.sim_seventeenthEntry : Built (@TreeColors.seventeenthEntry) (100000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixteenthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Reactor_total.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory17 : 2^TreeColors.seventeenthEntry < capacitor :=
  affordable Built.sim_seventeenthEntry (q:=128) (by decide) (by decide)

end
end Kinetic
