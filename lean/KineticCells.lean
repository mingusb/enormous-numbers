import KineticDivision

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


theorem Built.sim_Ratio_next : Built (@TreeColors.Ratio.next) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (((h1.prod h1).list).arr (h1.option))
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h10 := (h6.here).down h8
    let h12 := Area.nat.localize h8.plus
    let h13 := h12.prod h12
    let h20 := Area.nat.localize h13.plus
    let h22 := (h20.prod h20).list
    let h23 := h22.here
    let h27 := (h9.down h13).down h22
    let h28 := ((h10.down h13).down h22).call h27
    let h29 := Area.nat.localize h22.plus
    let h32 := (h13.here).down h22
    let h38 := (Live.snd h29 h29).call h32
    let h44 := ((Built.mul.localize h22.plus).call h27).call ((Live.fst h29 h29).call h32)
    let h50 := (Live.some h29).call (((Built.div.localize h22.plus).call h44).call h38)
    let h52 := (((Built.dvd.localize h22.plus).call h38).call h44).ite h50 (h28.call h23)
    let h56 := h8.every (h13.every (h22.every ((h28.call (((Live.cons (h29.prod h29)).call h32).call h23)).is h52)))
    refine Live.close (Live.solve (h6.lam ((h8.every (((h10.call h9).call (Live.nil h13)).is (Live.none h12))).and h56)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext x l
      induction l with
      | nil => exact (u x).symm
      | cons p ps ih => rw [TreeColors.Ratio.next,v,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Ratio.next.eq_1,@TreeColors.Ratio.next.eq_2⟩
  decide

theorem Built.sim_Ratio_Step : Built (@TreeColors.Ratio.Step) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (h1.prod h1).list
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h14 := ((Built.sim_Ratio_next.localize h7.plus).call ((h5.here).down h7)).call (((h3.here).down h5).down h7)
    exact Live.close (h3.lam (h5.lam (h7.lam (h14.is ((Live.some (Area.nat.localize h7.plus)).call (h7.here))))))
  decide

theorem Built.sim_Ratio_Halt : Built (@TreeColors.Ratio.Halt) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (h1.prod h1).list
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h11 := Area.nat.localize h9.plus
    let h16 := (((h3.here).down h5).down h7).down h9
    let h19 := (h7.here).down h9
    let h20 := ((Live.sim_Rewrite_Path h11).call ((Built.sim_Ratio_Step.localize h9.plus).call h16)).call h19
    let h29 := (((Built.sim_Ratio_next.localize h9.plus).call h10).call h16).is (Live.none h11)
    exact Live.close (h3.lam (h5.lam (h7.lam (h9.any (((h20.call (((h5.here).down h7).down h9)).call h10).and h29)))))
  decide

theorem Built.sim_Ratio_slots : Built (@TreeColors.Ratio.slots) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := ((Built.mul.localize h1.plus).call (Live.nat 4 h1.plus)).call (h1.here)
    exact Live.close (h1.lam (((Built.add.localize h1.plus).call h7).call (Live.nat 6 h1.plus)))
  decide

theorem Built.sim_Ratio_cap : Built (@TreeColors.Ratio.cap) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Built.power.localize h1.plus).call ((Built.sim_Ratio_slots.localize h1.plus).call (h1.here))
    exact Live.close (h1.lam (h6.call (h6.call (Live.nat 2 h1.plus))))
  decide

theorem Built.sim_Ratio_Small : Built (@TreeColors.Ratio.Small) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.here
    let h13 := (Built.sim_Ratio_cap.localize h3.plus).call ((h1.here).down h3)
    let h14 := ((Built.upto.localize h3.plus).call h4).call h13
    exact Live.close (h1.lam (h3.lam ((((Built.less.localize h3.plus).call (Live.nat 0 h3.plus)).call h4).and h14)))
  decide

theorem Built.sim_Ratio_Budget : Built (@TreeColors.Ratio.Budget) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := (h5.prod h5).list
    let h8 := h7.here
    let h11 := ((h1.here).down h3).down h7
    let h16 := Area.nat.localize h7.plus
    let h17 := h16.prod h16
    let h22 := (Built.sim_Ratio_slots.localize h7.plus).call h11
    let h24 := h17.here
    let h25 := Area.nat.localize h17.plus
    let h33 := (Built.sim_Ratio_Small.localize h17.plus).call (h11.down h17)
    let h40 := (h33.call ((Live.fst h25 h25).call h24)).and (h33.call ((Live.snd h25 h25).call h24))
    let h42 := h17.every ((((Live.mem (h25.prod h25)).call (h8.down h17)).call h24).imp h40)
    let h43 := (((Built.upto.localize h7.plus).call ((Live.length h17).call h8)).call h22).and h42
    let h45 := h7.lam ((((Built.sim_Ratio_Small.localize h7.plus).call h11).call ((h3.here).down h7)).and h43)
    exact Live.close (h1.lam (h3.lam h45))
  decide

theorem Built.sim_Ratio_Length : Built (@TreeColors.Ratio.Length) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.prod h7).list
    let h10 := h9.here
    let h16 := (h5.here).down h9
    let h17 := ((Built.sim_Ratio_Budget.localize h9.plus).call ((((h1.here).down h3).down h5).down h9)).call h16
    let h24 := (((Built.sim_Ratio_Halt.localize h9.plus).call h10).call h16).call (((h3.here).down h5).down h9)
    exact Live.close (h1.lam (h3.lam (h5.any (h9.any ((h17.call h10).and h24)))))
  decide

theorem Built.sim_Ratio_run : Built (@TreeColors.Ratio.run) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call ((Built.sim_Ratio_Length.localize h1.plus).call (h1.here))))
  decide

theorem Built.sim_twentyNinthEntry : Built (@TreeColors.twentyNinthEntry) (100000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentyEighthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Ratio_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory29 : 2^TreeColors.twentyNinthEntry < capacitor :=
  affordable Built.sim_twentyNinthEntry (q:=176) (by decide) (by decide)

namespace Paint_Cells_Cell

def encode : TreeColors.Cells.Cell → Signal
  | .blank => pair (digit 0) (digit 0)
  | .base => pair (digit 1) (digit 0)
  | .fuel => pair (digit 2) (digit 0)
  | .sweep => pair (digit 3) (digit 0)
  | .idle x0 => pair (digit 4) (pair (send x0) (digit 0))
  | .head x0 => pair (digit 5) (pair (send x0) (digit 0))

theorem unstamp {lft rgt : TreeColors.Cells.Cell} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | blank =>
    cases rgt with
    | blank =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | base =>
    cases rgt with
    | base =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | fuel =>
    cases rgt with
    | fuel =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | sweep =>
    cases rgt with
    | sweep =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | idle x0 =>
    cases rgt with
    | idle x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | head x0 =>
    cases rgt with
    | head x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Cells.Cell := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (has w (pair (digit 1) (digit 0))) ∧
  (has w (pair (digit 2) (digit 0))) ∧
  (has w (pair (digit 3) (digit 0))) ∧
  (∀ x0, has (field Nat) x0 → has w (pair (digit 4) (pair x0 (digit 0)))) ∧
  (∀ x0, has (field Nat) x0 → has w (pair (digit 5) (pair x0 (digit 0))))

theorem correct : stable (field TreeColors.Cells.Cell) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact sent TreeColors.Cells.Cell.blank
  · exact sent TreeColors.Cells.Cell.base
  · exact sent TreeColors.Cells.Cell.fuel
  · exact sent TreeColors.Cells.Cell.sweep
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (TreeColors.Cells.Cell.idle x0b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (TreeColors.Cells.Cell.head x0b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Cells.Cell, has w (send val) := by
  rintro w ⟨p0,p1,p2,p3,p4,p5⟩ val
  induction val with
  | blank => exact p0
  | base => exact p1
  | fuel => exact p2
  | sweep => exact p3
  | idle x0 => exact p4 _ (sent x0)
  | head x0 => exact p5 _ (sent x0)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h2 := Trace.zero (fun s : Signal => s)
    let h11 := h1.relay
    let h12 := Trace.input (fun s : Signal => s)
    let h14 := h12.pair (Trace.zero (extend (fun s : Signal => s)))
    let h17 := (Area.nat.trace (extend (fun s : Signal => s))).inside h12
    let h19 := (h17.ifThen (h11.inside ((Trace.digit 4 (extend (fun s : Signal => s))).pair h14))).forallWire
    let h23 := (h17.ifThen (h11.inside ((Trace.digit 5 (extend (fun s : Signal => s))).pair h14))).forallWire
    let h25 := (h1.inside ((Trace.digit 3 (fun s : Signal => s)).pair h2)).both (h19.both h23)
    let h26 := (h1.inside ((Trace.digit 2 (fun s : Signal => s)).pair h2)).both h25
    let h27 := (h1.inside ((Trace.digit 1 (fun s : Signal => s)).pair h2)).both h26
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair h2)).both h27)
  decide

end Paint_Cells_Cell

theorem Area.sim_Cells_Cell : Area TreeColors.Cells.Cell 20000 :=
  Area.closure Paint_Cells_Cell.correct Paint_Cells_Cell.covered Paint_Cells_Cell.check

theorem Built.sim_Cells_Cell_blank : Built TreeColors.Cells.Cell.blank 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Cells_Cell_base : Built TreeColors.Cells.Cell.base 10000000 := by
  apply Built.grow
  · exact (Trace.digit 1 _).pair (Trace.zero _)
  decide

theorem Built.sim_Cells_Cell_fuel : Built TreeColors.Cells.Cell.fuel 10000000 := by
  apply Built.grow
  · exact (Trace.digit 2 _).pair (Trace.zero _)
  decide

theorem Built.sim_Cells_Cell_sweep : Built TreeColors.Cells.Cell.sweep 10000000 := by
  apply Built.grow
  · exact (Trace.digit 3 _).pair (Trace.zero _)
  decide

theorem Built.sim_Cells_Cell_idle : Built TreeColors.Cells.Cell.idle 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 4 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Cells_Cell_head : Built TreeColors.Cells.Cell.head 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 5 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Cells_dead : Built (@TreeColors.Cells.dead) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    exact Live.close (h1.lam (Built.sim_Cells_Cell_blank.localize h1.plus))
  decide

theorem Built.sim_Cells_tick : Built (@TreeColors.Cells.tick) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Cells_Cell.localize (fun _ : Unit => digit 0)
    let h4 := (h1.prod (h1.prod h1)).arr h1
    let h8 := (Area.int.localize h4.plus).arr (Area.sim_Cells_Cell.localize h4.plus)
    let h10 := Area.int.localize h8.plus
    let h11 := h10.here
    let h14 := Area.sim_Cells_Cell.localize h10.plus
    let h17 := (h8.here).down h10
    let h22 := (Built.sim_Int_ofNat.localize h10.plus).call (Live.nat 1 h10.plus)
    let h24 := h17.call (((Built.int_sub.localize h10.plus).call h11).call h22)
    let h32 := h17.call (((Built.int_add.localize h10.plus).call h11).call h22)
    let h34 := ((Live.paired h14 (h14.prod h14)).call h24).call (((Live.paired h14 h14).call (h17.call h11)).call h32)
    exact Live.close (h4.lam (h8.lam (h10.lam ((((h4.here).down h8).down h10).call h34))))
  decide

theorem Built.sim_Cells_Move : Built (@TreeColors.Cells.Move) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Cells_Cell.localize (fun _ : Unit => digit 0)
    let h4 := (h1.prod (h1.prod h1)).arr h1
    let h8 := (Area.int.localize h4.plus).arr (Area.sim_Cells_Cell.localize h4.plus)
    let h12 := (Area.int.localize h8.plus).arr (Area.sim_Cells_Cell.localize h8.plus)
    let h14 := (h8.here).down h12
    let h23 := (((Built.sim_Cells_tick.localize h12.plus).call (((h4.here).down h8).down h12)).call h14).is (h12.here)
    exact Live.close (h4.lam (h8.lam (h12.lam (((h14.is (Built.sim_Cells_dead.localize h12.plus)).neg).and h23))))
  decide

theorem Built.sim_Cells_alphabet : Built (@TreeColors.Cells.alphabet) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Cells_Cell.localize h1.plus
    let h4 := Live.append h3
    let h5 := Live.cons h3
    let h15 := (h5.call (Built.sim_Cells_Cell_sweep.localize h1.plus)).call (Live.nil h3)
    let h16 := (h5.call (Built.sim_Cells_Cell_fuel.localize h1.plus)).call h15
    let h17 := (h5.call (Built.sim_Cells_Cell_base.localize h1.plus)).call h16
    let h21 := Live.map (Area.nat.localize h1.plus) h3
    let h29 := ((Built.mul.localize h1.plus).call (Live.nat 2 h1.plus)).call (h1.here)
    let h33 := (Built.range.localize h1.plus).call (((Built.add.localize h1.plus).call h29).call (Live.nat 1 h1.plus))
    let h38 := (h21.call (Built.sim_Cells_Cell_head.localize h1.plus)).call h33
    let h39 := (h4.call ((h21.call (Built.sim_Cells_Cell_idle.localize h1.plus)).call h33)).call h38
    exact Live.close (h1.lam ((h4.call ((h5.call (Built.sim_Cells_Cell_blank.localize h1.plus)).call h17)).call h39))
  decide

theorem Built.sim_Cells_sites : Built (@TreeColors.Cells.sites) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.int.localize h1.plus
    let h6 := Built.sim_Int_ofNat.localize h1.plus
    let h7 := Live.nat 1 h1.plus
    let h18 := (Built.range.localize h1.plus).call (((Built.add.localize h1.plus).call (h1.here)).call h7)
    let h19 := ((Live.map (Area.nat.localize h1.plus) h3).call h6).call h18
    exact Live.close (h1.lam (((Live.cons h3).call ((Built.int_neg.localize h1.plus).call (h6.call h7))).call h19))
  decide

theorem Live.sim_Cells_Limited {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Cells.Limited (A i)) (10000000000*u0 + 10000000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h4 := (Area.sim_Cells_Cell.localize h1.plus).list
    let h7 := (zA.down h1).down h4
    let h9 := h7.arr (Area.sim_Cells_Cell.localize h4.plus)
    let h11 := h7.down h9
    let h12 := h11.here
    let h19 := ((Live.mem (h11.down h11)).call ((((h1.here).down h4).down h9).down h11)).call h12
    let h26 := ((h9.here).down h11).call h12
    let h27 := ((Live.mem (Area.sim_Cells_Cell.localize h11.plus)).call (((h4.here).down h9).down h11)).call h26
    let h34 := h11.every ((h19.imp h27).and ((h19.neg).imp (h26.is (Built.sim_Cells_Cell_blank.localize h11.plus))))
    exact (h1.lam (h4.lam (h9.lam h34)))
  omega

theorem Built.sim_Cells_Budget : Built (@TreeColors.Cells.Budget) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Cells_Cell.localize h1.plus
    let h6 := (h3.prod (h3.prod h3)).arr h3
    let h10 := (Area.int.localize h6.plus).arr (Area.sim_Cells_Cell.localize h6.plus)
    let h12 := (h6.here).down h10
    let h13 := Area.sim_Cells_Cell.localize h10.plus
    let h14 := h13.prod h13
    let h16 := Built.sim_Cells_Cell_blank.localize h10.plus
    let h23 := (h12.call (((Live.paired h13 h14).call h16).call (((Live.paired h13 h13).call h16).call h16))).is h16
    let h29 := ((h1.here).down h6).down h10
    let h30 := (Built.sim_Cells_alphabet.localize h10.plus).call h29
    let h33 := ((Live.sim_Cells_Limited (h13.prod h14)).call ((Live.sim_Vanish_triples h13).call h30)).call h30
    let h38 := (Built.sim_Cells_sites.localize h10.plus).call h29
    let h41 := (((Live.sim_Cells_Limited (Area.int.localize h10.plus)).call h38).call h30).call (h10.here)
    exact Live.close (h1.lam (h6.lam (h10.lam (h23.and ((h33.call h12).and h41)))))
  decide

theorem Built.sim_Cells_Life : Built (@TreeColors.Cells.Life) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.sim_Cells_Cell.localize h3.plus
    let h8 := (h5.prod (h5.prod h5)).arr h5
    let h12 := (Area.int.localize h8.plus).arr (Area.sim_Cells_Cell.localize h8.plus)
    let h13 := h12.here
    let h19 := (h8.here).down h12
    let h20 := ((Built.sim_Cells_Budget.localize h12.plus).call ((((h1.here).down h3).down h8).down h12)).call h19
    let h25 := Live.sim_Rewrite_Path ((Area.int.localize h12.plus).arr (Area.sim_Cells_Cell.localize h12.plus))
    let h31 := (h25.call ((Built.sim_Cells_Move.localize h12.plus).call h19)).call (((h3.here).down h8).down h12)
    let h37 := h8.any (h12.any ((h20.call h13).and ((h31.call h13).call (Built.sim_Cells_dead.localize h12.plus))))
    exact Live.close (h1.lam (h3.lam h37))
  decide

theorem Built.sim_Cells_run : Built (@TreeColors.Cells.run) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call ((Built.sim_Cells_Life.localize h1.plus).call (h1.here))))
  decide

theorem Built.sim_thirtiethEntry : Built (@TreeColors.thirtiethEntry) (1000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentyNinthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Cells_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory30 : 2^TreeColors.thirtiethEntry < capacitor :=
  affordable Built.sim_thirtiethEntry (q:=180) (by decide) (by decide)

end
end Kinetic
