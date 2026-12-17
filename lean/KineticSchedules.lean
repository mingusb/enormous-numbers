import KineticSignals

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


theorem Built.sim_Positions_same : Built (@TreeColors.Positions.same) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Area.nat.localize h1.plus).arr (Area.prop.localize h1.plus)
    let h8 := (Area.nat.localize h5.plus).list
    let h11 := (Area.nat.localize h8.plus).list
    let h13 := Area.nat.localize h11.plus
    let h14 := h13.here
    let h21 := ((Built.less.localize h13.plus).call h14).call (((((h1.here).down h5).down h8).down h11).down h13)
    let h27 := Live.lookup (Area.nat.localize h13.plus)
    let h35 := ((h27.call (((h8.here).down h11).down h13)).call h14).is ((h27.call ((h11.here).down h13)).call h14)
    let h40 := h8.lam (h11.lam (h13.every (h21.imp ((((((h5.here).down h8).down h11).down h13).call h14).imp h35))))
    exact Live.close (h1.lam (h5.lam h40))
  decide

theorem Built.sim_Positions_part : Built (@TreeColors.Positions.part) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h7 := (Area.nat.localize h4.plus).list
    let h8 := h7.here
    let h9 := Area.nat.localize h7.plus
    let h18 := ((Live.length h9).call h8).is (((h1.here).down h4).down h7)
    exact Live.close (h1.lam (h4.lam (h7.lam ((((Live.sim_List_Sublist h9).call h8).call ((h4.here).down h7)).and h18))))
  decide

theorem Live.sim_Positions_canonical {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Positions.canonical (A i)) (100000000000000*u0 + 100000000000000) := by
  apply Live.bump
  · let h1 := Area.nat.localize e
    let h5 := (Area.nat.localize h1.plus).arr (Area.prop.localize h1.plus)
    let h11 := ((Area.nat.localize h5.plus).list).arr ((zA.down h1).down h5)
    let h14 := (Area.nat.localize h11.plus).list
    let h17 := (Area.nat.localize h14.plus).list
    let h20 := (Area.nat.localize h17.plus).list
    let h21 := h20.here
    let h27 := (((((h1.here).down h5).down h11).down h14).down h17).down h20
    let h31 := ((Built.sim_Positions_part.localize h20.plus).call h27).call (((h14.here).down h17).down h20)
    let h32 := (h17.here).down h20
    let h37 := (((h11.here).down h14).down h17).down h20
    let h46 := ((((h5.here).down h11).down h14).down h17).down h20
    let h49 := ((((Built.sim_Positions_same.localize h20.plus).call h27).call h46).call h32).call h21
    let h53 := h20.every ((h31.call h32).imp ((h31.call h21).imp (((h37.call h32).is (h37.call h21)).iff h49)))
    exact (h1.lam (h5.lam (h11.lam (h14.lam (h17.every h53)))))
  omega

theorem Built.sim_Positions_long : Built (@TreeColors.Positions.long) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := (Area.nat.localize h3.plus).list
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h10 := Area.nat.localize h8.plus
    let h12 := (h6.here).down h8
    let h16 := Built.add.localize h8.plus
    let h24 := ((h3.here).down h6).down h8
    let h27 := Live.nat 1 h8.plus
    let h28 := (h16.call ((h16.call ((h16.call ((((h1.here).down h3).down h6).down h8)).call h9)).call h24)).call h27
    let h32 := ((Built.upto.localize h8.plus).call h28).call ((Live.length h10).call h12)
    exact Live.close (h1.lam (h3.lam (h6.lam (h8.any ((((Live.mem h10).call h12).call h9).and h32)))))
  decide

theorem Built.sim_Positions_found : Built (@TreeColors.Positions.found) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.list).arr h7
    let h12 := (Area.nat.localize h9.plus).list
    let h13 := h12.here
    let h14 := Area.nat.localize h12.plus
    let h16 := h14.here
    let h17 := Area.nat.localize h14.plus
    let h24 := h14.lam (h17.lam (((Built.less.localize h17.plus).call (h17.here)).call (h16.down h17)))
    let h36 := ((Built.less.localize h14.plus).call h16).call ((((h5.here).down h9).down h12).down h14)
    let h44 := (Built.sim_Positions_long.localize h12.plus).call (((((h1.here).down h3).down h5).down h9).down h12)
    let h47 := (((h3.here).down h5).down h9).down h12
    let h51 := h14.arr (Area.prop.localize h12.plus)
    let h57 := ((Live.sim_Positions_canonical (Area.nat.localize h51.plus)).call (h47.down h51)).call (h51.here)
    let h63 := h51.any ((h57.call (((h9.here).down h12).down h51)).call (h13.down h51))
    let h64 := ((h44.call h47).call h13).and h63
    let h65 := (h14.every ((((Live.mem h17).call (h13.down h14)).call h16).imp h36)).and h64
    let h70 := h3.lam (h5.lam (h9.lam (h12.any ((((Live.sim_List_Pairwise h14).call h24).call h13).and h65))))
    exact Live.close (h1.lam h70)
  decide

theorem Built.sim_Positions_avoids : Built (@TreeColors.Positions.avoids) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.list).arr h7
    let h17 := ((h3.here).down h5).down h9
    let h18 := ((Built.sim_Positions_found.localize h9.plus).call ((((h1.here).down h3).down h5).down h9)).call h17
    exact Live.close (h1.lam (h3.lam (h5.lam (h9.any (((h18.call ((h5.here).down h9)).call (h9.here)).neg)))))
  decide

theorem Built.sim_Positions_endPoint : Built (@TreeColors.Positions.endPoint) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h9 := ((Built.sim_Positions_avoids.localize h3.plus).call ((h1.here).down h3)).call (h3.here)
    exact Live.close (h1.lam (h3.lam ((Built.peak.localize h3.plus).call h9)))
  decide

theorem Built.sim_Reciprocals_cash : Built (@TreeColors.Reciprocals.cash) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.here
    let h8 := Area.nat.localize h2.plus
    let h9 := h8.here
    let h10 := h3.down h8
    let h14 := h10.call h9
    let h19 := ((Built.add.localize h8.plus).call h14).call (Live.nat 1 h8.plus)
    let h22 := h8.every ((h10.call (h9.succ)).is (((Built.mul.localize h8.plus).call h14).call h19))
    refine Live.close (Live.solve (h2.lam (((h3.call (Live.nat 0 h2.plus)).is (Live.nat 1 h2.plus)).and h22)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Reciprocals.cash.eq_1,t0]
      | succ m ih => rw [TreeColors.Reciprocals.cash.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Reciprocals.cash.eq_1,@TreeColors.Reciprocals.cash.eq_2⟩
  decide

theorem Built.sim_Reciprocals_best : Built (@TreeColors.Reciprocals.best) (100000000) := by
  apply Built.grow
  · refine Live.close (Live.congr (Built.sim_Reciprocals_cash.localize (fun _ : Unit => digit 0)) ?_)
    intro _;funext n;exact (TreeColors.Reciprocals.sharp n).symm
  decide

theorem Built.sim_Reciprocals_cost : Built (@TreeColors.Reciprocals.cost) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Built.sim_Signals_time.localize h1.plus).call (h1.here)
    exact Live.close (h1.lam ((Built.sim_Reciprocals_best.localize h1.plus).call h5))
  decide

theorem Built.sim_sixtySeventhEntry : Built (@TreeColors.sixtySeventhEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixtySixthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Positions_endPoint.localize (fun _ : Unit => digit 0)).call h2).call h2)
  decide

theorem Built.sim_sixtyEighthEntry : Built (@TreeColors.sixtyEighthEntry) (100000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixtySeventhEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Reciprocals_cost.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_sixtyNinthEntry : Built (@TreeColors.sixtyNinthEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h6 := Built.sim_sixtyEighthEntry.localize (fun _ : Unit => digit 0)
    let h7 := (Built.sim_Signals_time.localize (fun _ : Unit => digit 0)).call h6
    let h10 := ((Built.add.localize (fun _ : Unit => digit 0)).call h7).call (Live.nat 1 (fun _ : Unit => digit 0))
    let h11 := ((Built.power.localize (fun _ : Unit => digit 0)).call (Live.nat 2 (fun _ : Unit => digit 0))).call h10
    refine Live.close (Live.congr h11 ?_)
    intro _
    have h := TreeColors.Signals.lower TreeColors.sixtyEighthLarge
    exact (TreeColors.Wave.sharp (Nat.zero_lt_of_lt h)).symm
  decide

namespace Paint_Quotes_Request

def encode : TreeColors.Quotes.Request → Signal
  | .stop => pair (digit 0) (digit 0)
  | .ask x0 => pair (digit 1) (pair (graph (fun i => encode (x0 i))) (digit 0))

theorem unstamp {lft rgt : TreeColors.Quotes.Request} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | stop =>
    cases rgt with
    | stop =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | ask x0 ih0 =>
    cases rgt with
    | ask x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := funext fun n => ih0 n (graphInj (pairEq.mp q).1 n)
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Quotes.Request := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (∀ x0, layerIn w x0 → has w (pair (digit 1) (pair x0 (digit 0))))

theorem correct : stable (field TreeColors.Quotes.Request) := by
  refine ⟨?_,?_⟩
  · exact sent TreeColors.Quotes.Request.stop
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := unmap (α:=TreeColors.Quotes.Request) h0
    exact sent (TreeColors.Quotes.Request.ask x0b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Quotes.Request, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | stop => exact p0
  | ask x0 ih0 => exact p1 _ (mappedIn x0 w ih0)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h5 := h1.relay
    let h6 := Trace.input (fun s : Signal => s)
    let h8 := h6.pair (Trace.zero (extend (fun s : Signal => s)))
    let h13 := ((h5.layer h6).ifThen (h5.inside ((Trace.digit 1 (extend (fun s : Signal => s))).pair h8))).forallWire
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair (Trace.zero (fun s : Signal => s)))).both h13)
  decide

end Paint_Quotes_Request

theorem Area.sim_Quotes_Request : Area TreeColors.Quotes.Request 20000 :=
  Area.closure Paint_Quotes_Request.correct Paint_Quotes_Request.covered Paint_Quotes_Request.check

theorem Built.sim_Quotes_Request_stop : Built TreeColors.Quotes.Request.stop 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Quotes_Request_ask : Built TreeColors.Quotes.Request.ask 10000000 := by
  apply Built.grow
  · apply Routed.abs (Area.nat.arr Area.sim_Quotes_Request)
    exact (Trace.digit 1 _).pair ((Routed.var _ (Nat → TreeColors.Quotes.Request)).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Quotes_value : Built (@TreeColors.Quotes.value) (10000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.sim_Quotes_Request.localize (fun _ : Unit => digit 0)).arr (h2.arr h2)
    let h5 := h4.here
    let h8 := Area.nat.localize h4.plus
    let h14 := h8.lam (((Built.add.localize h8.plus).call (h8.here)).call (Live.nat 1 h8.plus))
    let h17 := h8.arr (Area.sim_Quotes_Request.localize h4.plus)
    let h18 := h17.here
    let h19 := h5.down h17
    let h23 := Area.nat.localize h17.plus
    let h24 := h23.here
    let h25 := h19.down h23
    let h26 := h18.down h23
    let h30 := (h25.call (h26.call (Live.nat 0 h23.plus))).call h24
    let h37 := h23.lam ((h25.call (h26.call h30)).call (((Built.add.localize h23.plus).call h24).call h30))
    let h39 := h17.every ((h19.call ((Built.sim_Quotes_Request_ask.localize h17.plus).call h18)).is h37)
    refine Live.close (Live.solve (h4.lam (((h5.call (Built.sim_Quotes_Request_stop.localize h4.plus)).is h14).and h39)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨s,a⟩
      funext p
      induction p with
      | stop => exact s.symm
      | ask g ih => rw [TreeColors.Quotes.value,a];simp only [ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Quotes.value.eq_1,@TreeColors.Quotes.value.eq_2⟩
  decide

theorem Built.sim_Quotes_level : Built (@TreeColors.Quotes.level) (10000000000) := by
  apply Built.grow
  · let h2 := Area.sim_Quotes_Request.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (h2.arr h2)
    let h5 := h4.here
    let h8 := Area.sim_Quotes_Request.localize h4.plus
    let h11 := Area.nat.localize h8.plus
    let h12 := h11.here
    let h16 := h8.lam ((Built.sim_Quotes_Request_ask.localize h8.plus).call (h11.lam ((h8.here).down h11)))
    let h18 := Area.nat.localize h4.plus
    let h19 := h18.here
    let h20 := h5.down h18
    let h23 := Area.sim_Quotes_Request.localize h18.plus
    let h26 := Area.nat.localize h23.plus
    let h34 := ((h20.down h23).down h26).call ((h19.down h23).down h26)
    let h37 := (h23.here).down h26
    let h38 := (((Live.sim_repeatOp (Area.sim_Quotes_Request.localize h26.plus)).call h34).call (h26.here)).call h37
    let h41 := h23.lam ((Built.sim_Quotes_Request_ask.localize h23.plus).call (h26.lam h38))
    refine Live.close (Live.solve (h4.lam (((h5.call (Live.nat 0 h4.plus)).is h16).and (h18.every ((h20.call (h19.succ)).is h41)))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Quotes.level.eq_1,t0]
      | succ m ih => rw [TreeColors.Quotes.level.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Quotes.level.eq_1,@TreeColors.Quotes.level.eq_2⟩
  decide

theorem Built.sim_Quotes_schedule : Built (@TreeColors.Quotes.schedule) (100000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Quotes_Request.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h5 := h4.here
    let h9 := (Built.sim_Quotes_level.localize h4.plus).call h5
    let h12 := (h1.here).down h4
    let h14 := h4.lam ((((Live.sim_repeatOp (Area.sim_Quotes_Request.localize h4.plus)).call h9).call h5).call h12)
    exact Live.close (h1.lam ((Built.sim_Quotes_Request_ask.localize h1.plus).call h14))
  decide

theorem Built.sim_Quotes_cost : Built (@TreeColors.Quotes.cost) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h6 := Built.sim_Quotes_schedule.localize h1.plus
    let h9 := Built.sim_Quotes_Request_stop.localize h1.plus
    let h10 := (((Live.sim_repeatOp (Area.sim_Quotes_Request.localize h1.plus)).call h6).call h2).call h9
    exact Live.close (h1.lam (((Built.sim_Quotes_value.localize h1.plus).call h10).call h2))
  decide

theorem Built.sim_seventiethEntry : Built (@TreeColors.seventiethEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_sixtyNinthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Quotes_cost.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 680 in
theorem victory70 : 2^TreeColors.seventiethEntry < capacitor :=
  affordable Built.sim_seventiethEntry (q:=340) (by decide) (by decide)

end
end Kinetic
