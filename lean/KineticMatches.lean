import KineticIdeals

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


theorem Area.option {A : Type} [Code A] {n : Nat} (h : Area A n) : Area (Option A) (n+1+55) :=
  (h.localize (fun _ : Unit => digit 0)).option.close

namespace Paint_MatchBox_Sign

def encode : TreeColors.MatchBox.Sign → Signal
  | .ink x0 => pair (digit 0) (pair (send x0) (digit 0))
  | .bar => pair (digit 1) (digit 0)
  | .tick => pair (digit 2) (digit 0)
  | .start => pair (digit 3) (digit 0)
  | .stop => pair (digit 4) (digit 0)

theorem unstamp {lft rgt : TreeColors.MatchBox.Sign} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | ink x0 =>
    cases rgt with
    | ink x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | bar =>
    cases rgt with
    | bar =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | tick =>
    cases rgt with
    | tick =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | start =>
    cases rgt with
    | start =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | stop =>
    cases rgt with
    | stop =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.MatchBox.Sign := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0, has (field (Option Nat)) x0 → has w (pair (digit 0) (pair x0 (digit 0)))) ∧
  (has w (pair (digit 1) (digit 0))) ∧
  (has w (pair (digit 2) (digit 0))) ∧
  (has w (pair (digit 3) (digit 0))) ∧
  (has w (pair (digit 4) (digit 0)))

theorem correct : stable (field TreeColors.MatchBox.Sign) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=(Option Nat)) h0
    exact sent (TreeColors.MatchBox.Sign.ink x0b)
  · exact sent TreeColors.MatchBox.Sign.bar
  · exact sent TreeColors.MatchBox.Sign.tick
  · exact sent TreeColors.MatchBox.Sign.start
  · exact sent TreeColors.MatchBox.Sign.stop

theorem covered : ∀ w, stable w → ∀ val : TreeColors.MatchBox.Sign, has w (send val) := by
  rintro w ⟨p0,p1,p2,p3,p4⟩ val
  induction val with
  | ink x0 => exact p0 _ (sent x0)
  | bar => exact p1
  | tick => exact p2
  | start => exact p3
  | stop => exact p4

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h3 := Trace.input (fun s : Signal => s)
    let h5 := h3.pair (Trace.zero (extend (fun s : Signal => s)))
    let h8 := ((Area.option Area.nat).trace (extend (fun s : Signal => s))).inside h3
    let h10 := (h8.ifThen ((h1.relay).inside ((Trace.digit 0 (extend (fun s : Signal => s))).pair h5))).forallWire
    let h11 := Trace.zero (fun s : Signal => s)
    let h19 := h1.inside ((Trace.digit 4 (fun s : Signal => s)).pair h11)
    let h20 := (h1.inside ((Trace.digit 3 (fun s : Signal => s)).pair h11)).both h19
    let h21 := (h1.inside ((Trace.digit 2 (fun s : Signal => s)).pair h11)).both h20
    exact (h10.both ((h1.inside ((Trace.digit 1 (fun s : Signal => s)).pair h11)).both h21))
  decide

end Paint_MatchBox_Sign

theorem Area.sim_MatchBox_Sign : Area TreeColors.MatchBox.Sign 20000 :=
  Area.closure Paint_MatchBox_Sign.correct Paint_MatchBox_Sign.covered Paint_MatchBox_Sign.check

theorem Built.sim_MatchBox_Sign_ink : Built TreeColors.MatchBox.Sign.ink 10000000 := by
  apply Built.grow
  · apply Routed.abs (Area.option Area.nat)
    exact (Trace.digit 0 _).pair ((Routed.var _ (Option Nat)).trace.pair (Trace.zero _))
  decide

theorem Built.sim_MatchBox_Sign_bar : Built TreeColors.MatchBox.Sign.bar 10000000 := by
  apply Built.grow
  · exact (Trace.digit 1 _).pair (Trace.zero _)
  decide

theorem Built.sim_MatchBox_Sign_tick : Built TreeColors.MatchBox.Sign.tick 10000000 := by
  apply Built.grow
  · exact (Trace.digit 2 _).pair (Trace.zero _)
  decide

theorem Built.sim_MatchBox_Sign_start : Built TreeColors.MatchBox.Sign.start 10000000 := by
  apply Built.grow
  · exact (Trace.digit 3 _).pair (Trace.zero _)
  decide

theorem Built.sim_MatchBox_Sign_stop : Built TreeColors.MatchBox.Sign.stop 10000000 := by
  apply Built.grow
  · exact (Trace.digit 4 _).pair (Trace.zero _)
  decide

theorem Built.sim_MatchBox_alphabet : Built (@TreeColors.MatchBox.alphabet) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_MatchBox_Sign.localize h1.plus
    let h5 := Live.cons h3
    let h15 := Area.nat.localize h1.plus
    let h20 := (h5.call ((Built.sim_MatchBox_Sign_ink.localize h1.plus).call (Live.none h15))).call (Live.nil h3)
    let h21 := (h5.call (Built.sim_MatchBox_Sign_stop.localize h1.plus)).call h20
    let h22 := (h5.call (Built.sim_MatchBox_Sign_start.localize h1.plus)).call h21
    let h23 := (h5.call (Built.sim_MatchBox_Sign_tick.localize h1.plus)).call h22
    let h31 := (Live.some (Area.nat.localize h15.plus)).call (h15.here)
    let h39 := ((Built.add.localize h1.plus).call (h1.here)).call (Live.nat 1 h1.plus)
    let h40 := (Built.range.localize h1.plus).call h39
    let h41 := ((Live.map h15 h3).call (h15.lam ((Built.sim_MatchBox_Sign_ink.localize h15.plus).call h31))).call h40
    let h42 := ((Live.append h3).call ((h5.call (Built.sim_MatchBox_Sign_bar.localize h1.plus)).call h23)).call h41
    exact Live.close (h1.lam h42)
  decide

theorem Built.sim_MatchBox_Small : Built (@TreeColors.MatchBox.Small) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.sim_MatchBox_Sign.localize h1.plus).list
    let h5 := h4.here
    let h6 := Area.sim_MatchBox_Sign.localize h4.plus
    let h16 := (h1.here).down h4
    let h20 := (Built.power.localize h4.plus).call (((Built.add.localize h4.plus).call h16).call (Live.nat 6 h4.plus))
    let h23 := ((Built.upto.localize h4.plus).call ((Live.length h6).call h5)).call (h20.call (Live.nat 2 h4.plus))
    let h24 := h6.here
    let h26 := Live.mem (Area.sim_MatchBox_Sign.localize h6.plus)
    let h34 := (h26.call ((Built.sim_MatchBox_alphabet.localize h6.plus).call (h16.down h6))).call h24
    let h38 := ((h5.is (Live.nil h6)).neg).and (h23.and (h6.every (((h26.call (h5.down h6)).call h24).imp h34)))
    exact Live.close (h1.lam (h4.lam h38))
  decide

theorem Built.sim_MatchBox_Budget : Built (@TreeColors.MatchBox.Budget) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.sim_MatchBox_Sign.localize h1.plus).list
    let h6 := (h4.prod h4).list
    let h7 := h6.here
    let h10 := (Area.sim_MatchBox_Sign.localize h6.plus).list
    let h11 := h10.prod h10
    let h17 := (h1.here).down h6
    let h21 := (Built.power.localize h6.plus).call (((Built.add.localize h6.plus).call h17).call (Live.nat 6 h6.plus))
    let h24 := ((Built.upto.localize h6.plus).call ((Live.length h11).call h7)).call (h21.call (Live.nat 2 h6.plus))
    let h25 := h11.here
    let h27 := (Area.sim_MatchBox_Sign.localize h11.plus).list
    let h35 := (Built.sim_MatchBox_Small.localize h11.plus).call (h17.down h11)
    let h42 := (h35.call ((Live.fst h27 h27).call h25)).and (h35.call ((Live.snd h27 h27).call h25))
    let h46 := h6.lam (h24.and (h11.every ((((Live.mem (h27.prod h27)).call (h7.down h11)).call h25).imp h42)))
    exact Live.close (h1.lam h46)
  decide

theorem Built.sim_MatchBox_top : Built (@TreeColors.MatchBox.top) (1000000000000000) := by
  apply Built.grow
  · let h2 := (Area.sim_MatchBox_Sign.localize (fun _ : Unit => digit 0)).list
    let h4 := (h2.prod h2).list
    let h6 := Area.sim_MatchBox_Sign.localize h4.plus
    let h7 := h6.list
    exact Live.close (h4.lam (((Live.flatMap (h7.prod h7) h6).call (Live.fst h7 h7)).call (h4.here)))
  decide

theorem Built.sim_MatchBox_bot : Built (@TreeColors.MatchBox.bot) (10000000000000000) := by
  apply Built.grow
  · let h2 := (Area.sim_MatchBox_Sign.localize (fun _ : Unit => digit 0)).list
    let h4 := (h2.prod h2).list
    let h6 := Area.sim_MatchBox_Sign.localize h4.plus
    let h7 := h6.list
    exact Live.close (h4.lam (((Live.flatMap (h7.prod h7) h6).call (Live.snd h7 h7)).call (h4.here)))
  decide

theorem Built.sim_MatchBox_Legal : Built (@TreeColors.MatchBox.Legal) (100000000000000000) := by
  apply Built.grow
  · let h2 := (Area.sim_MatchBox_Sign.localize (fun _ : Unit => digit 0)).list
    let h4 := (h2.prod h2).list
    let h7 := (Area.sim_MatchBox_Sign.localize h4.plus).list
    let h9 := (h7.prod h7).list
    let h12 := (Area.sim_MatchBox_Sign.localize h9.plus).list
    let h13 := h12.prod h12
    let h14 := h13.here
    let h16 := (Area.sim_MatchBox_Sign.localize h13.plus).list
    let h18 := Live.mem (h16.prod h16)
    let h26 := ((h18.call ((h9.here).down h13)).call h14).imp ((h18.call (((h4.here).down h9).down h13)).call h14)
    exact Live.close (h4.lam (h9.lam (h13.every h26)))
  decide

theorem Built.sim_MatchBox_Match : Built (@TreeColors.MatchBox.Match) (1000000000000000000) := by
  apply Built.grow
  · let h2 := (Area.sim_MatchBox_Sign.localize (fun _ : Unit => digit 0)).list
    let h4 := (h2.prod h2).list
    let h6 := Area.nat.localize h4.plus
    let h9 := (Area.sim_MatchBox_Sign.localize h6.plus).list
    let h11 := (h9.prod h9).list
    let h12 := h11.here
    let h19 := (Area.sim_MatchBox_Sign.localize h11.plus).list
    let h20 := h19.prod h19
    let h31 := (Built.sim_MatchBox_bot.localize h11.plus).call h12
    let h33 := ((h12.is (Live.nil h20)).neg).and (((Built.sim_MatchBox_top.localize h11.plus).call h12).is h31)
    let h34 := (((Live.length h20).call h12).is ((h6.here).down h11)).and h33
    let h35 := (((Built.sim_MatchBox_Legal.localize h11.plus).call (((h4.here).down h6).down h11)).call h12).and h34
    exact Live.close (h4.lam (h6.lam (h11.any h35)))
  decide

theorem Built.sim_MatchBox_First : Built (@TreeColors.MatchBox.First) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.sim_MatchBox_Sign.localize h1.plus).list
    let h6 := (h4.prod h4).list
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h14 := (h6.here).down h8
    let h19 := Area.nat.localize h8.plus
    let h20 := h19.here
    let h28 := ((Built.upto.localize h19.plus).call (h9.down h19)).call h20
    let h30 := h19.every ((((Built.sim_MatchBox_Match.localize h19.plus).call (h14.down h19)).call h20).imp h28)
    let h31 := (((Built.sim_MatchBox_Match.localize h8.plus).call h14).call h9).and h30
    let h32 := (((Built.sim_MatchBox_Budget.localize h8.plus).call (((h1.here).down h6).down h8)).call h14).and h31
    exact Live.close (h1.lam (h6.lam (h8.lam h32)))
  decide

theorem Built.sim_MatchBox_size : Built (@TreeColors.MatchBox.size) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h7 := (Area.sim_MatchBox_Sign.localize h4.plus).list
    let h9 := (h7.prod h7).list
    let h15 := ((Built.sim_MatchBox_First.localize h9.plus).call (((h1.here).down h4).down h9)).call (h9.here)
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam (h9.any (h15.call ((h4.here).down h9))))))
  decide

theorem Built.sim_twentyThirdEntry : Built (@TreeColors.twentyThirdEntry) (100000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentySecondEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_MatchBox_size.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory23 : 2^TreeColors.twentyThirdEntry < capacitor :=
  affordable Built.sim_twentyThirdEntry (q:=152) (by decide) (by decide)

end
end Kinetic
