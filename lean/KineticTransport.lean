import KineticEnclosures

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Levels_Plan

def encode : TreeColors.Levels.Plan → Signal
  | .bud => pair (digit 0) (digit 0)
  | .fan x0 => pair (digit 1) (pair (graph (fun i => encode (x0 i))) (digit 0))

theorem unstamp {lft rgt : TreeColors.Levels.Plan} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | bud =>
    cases rgt with
    | bud =>
      rfl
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

instance : Code TreeColors.Levels.Plan := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (∀ x0, layerIn w x0 → has w (pair (digit 1) (pair x0 (digit 0))))

theorem correct : stable (field TreeColors.Levels.Plan) := by
  refine ⟨?_,?_⟩
  · exact sent TreeColors.Levels.Plan.bud
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := unmap (α:=TreeColors.Levels.Plan) h0
    exact sent (TreeColors.Levels.Plan.fan x0b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Levels.Plan, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | bud => exact p0
  | fan x0 ih0 => exact p1 _ (mappedIn x0 w ih0)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h5 := h1.relay
    let h6 := Trace.input (fun s : Signal => s)
    let h8 := h6.pair (Trace.zero (extend (fun s : Signal => s)))
    let h13 := ((h5.layer h6).ifThen (h5.inside ((Trace.digit 1 (extend (fun s : Signal => s))).pair h8))).forallWire
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair (Trace.zero (fun s : Signal => s)))).both h13)
  decide

end Paint_Levels_Plan

theorem Area.sim_Levels_Plan : Area TreeColors.Levels.Plan 20000 :=
  Area.closure Paint_Levels_Plan.correct Paint_Levels_Plan.covered Paint_Levels_Plan.check

theorem Built.sim_Levels_Plan_bud : Built TreeColors.Levels.Plan.bud 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Levels_Plan_fan : Built TreeColors.Levels.Plan.fan 10000000 := by
  apply Built.grow
  · apply Routed.abs (Area.nat.arr Area.sim_Levels_Plan)
    exact (Trace.digit 1 _).pair ((Routed.var _ (Nat → TreeColors.Levels.Plan)).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Freight_demands : Built (@TreeColors.Freight.demands) (10000000000000) := by
  apply Built.grow
  · let h2 := (Area.int.localize (fun _ : Unit => digit 0)).list
    let h3 := h2.arr h2
    let h4 := h3.here
    let h5 := Area.int.localize h3.plus
    let h6 := Live.nil h5
    let h9 := h5.here
    let h10 := h4.down h5
    let h11 := Area.int.localize h5.plus
    let h12 := Live.cons h11
    let h14 := Live.nil h11
    let h21 := (h12.call ((Built.sim_Int_ofNat.localize h5.plus).call (Live.nat 0 h5.plus))).call h14
    let h26 := (Area.int.localize h11.plus).list
    let h29 := (h10.down h11).down h26
    let h31 := Live.cons (Area.int.localize h26.plus)
    let h33 := (h9.down h11).down h26
    let h35 := (h11.here).down h26
    let h37 := (h31.call h35).call (h26.here)
    let h45 := (h31.call (((Built.int_sub.localize h26.plus).call h33).call h35)).call (h29.call h37)
    let h49 := h5.every (h11.every (h26.every ((h29.call ((h31.call h33).call h37)).is h45)))
    refine Live.close (Live.solve (h3.lam (((h4.call h6).is h6).and ((h5.every ((h10.call ((h12.call h9).call h14)).is h21)).and h49))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b,c⟩
      funext l
      induction l with
      | nil => exact a.symm
      | cons x l ih =>
        cases l with
        | nil => exact (b x).symm
        | cons y l => rw [TreeColors.Freight.demands,c,ih]
    rintro rfl
    exact ⟨@TreeColors.Freight.demands.eq_1,@TreeColors.Freight.demands.eq_2,
      @TreeColors.Freight.demands.eq_3⟩
  decide

theorem Built.sim_Freight_cost : Built (@TreeColors.Freight.cost) (10000000000000) := by
  apply Built.grow
  · let h4 := ((Area.int.localize (fun _ : Unit => digit 0)).list).arr (Area.nat.localize (fun _ : Unit => digit 0))
    let h5 := h4.here
    let h6 := Area.int.localize h4.plus
    let h13 := (Area.int.localize h6.plus).list
    let h14 := h13.here
    let h16 := (h5.down h6).down h13
    let h19 := (h6.here).down h13
    let h28 := ((Built.add.localize h13.plus).call ((Built.int_abs.localize h13.plus).call h19)).call (h16.call h14)
    let h31 := h6.every (h13.every ((h16.call (((Live.cons (Area.int.localize h13.plus)).call h19).call h14)).is h28))
    refine Live.close (Live.solve (h4.lam (((h5.call (Live.nil h6)).is (Live.nat 0 h4.plus)).and h31)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      induction l with
      | nil => exact b.symm
      | cons x l ih => rw [TreeColors.Freight.cost,t,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Freight.cost.eq_1,@TreeColors.Freight.cost.eq_2⟩
  decide

theorem Built.sim_Freight_manifest : Built (@TreeColors.Freight.manifest) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h7 := (Area.int.localize h4.plus).list
    let h8 := h7.here
    let h10 := Area.int.localize h7.plus
    let h14 := (h4.here).down h7
    let h16 := h10.here
    let h27 := h14.down h10
    let h28 := ((Built.sim_Desk_Spectrum.localize h10.plus).call ((((h2.here).down h4).down h7).down h10)).call h27
    let h31 := h28.call ((Built.int_abs.localize h10.plus).call h16)
    let h33 := h10.every ((((Live.mem (Area.int.localize h10.plus)).call (h8.down h10)).call h16).imp h31)
    let h36 := h4.lam (h7.lam ((((Built.upto.localize h7.plus).call ((Live.length h10).call h8)).call h14).and h33))
    exact Live.close (h2.lam h36)
  decide

theorem Built.sim_Freight_saved : Built (@TreeColors.Freight.saved) (100000000000000000) := by
  apply Built.grow
  · let h2 := (Area.int.localize (fun _ : Unit => digit 0)).list
    let h4 := Area.nat.localize h2.plus
    let h7 := (Area.int.localize h4.plus).list
    let h8 := h7.here
    let h9 := Built.sim_Freight_demands.localize h7.plus
    let h19 := (h4.here).down h7
    let h20 := ((Built.upto.localize h7.plus).call ((Built.sim_Freight_cost.localize h7.plus).call h8)).call h19
    exact Live.close (h2.lam (h4.lam (h7.any (((h9.call h8).is (h9.call (((h2.here).down h4).down h7))).and h20))))
  decide

theorem Built.sim_Freight_service : Built (@TreeColors.Freight.service) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h9 := (Area.int.localize h6.plus).list
    let h10 := h9.here
    let h17 := ((h4.here).down h6).down h9
    let h18 := ((Built.sim_Freight_manifest.localize h9.plus).call ((((h2.here).down h4).down h6).down h9)).call h17
    let h24 := (h18.call h10).imp (((Built.sim_Freight_saved.localize h9.plus).call h10).call ((h6.here).down h9))
    exact Live.close (h2.lam (h4.lam (h6.lam (h9.every h24))))
  decide

theorem Built.sim_Freight_price : Built (@TreeColors.Freight.price) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Freight_service.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Live.sim_Levels_traverse {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Levels.traverse (A i)) (100000*u0 + 100000) := by
  apply Live.bump
  · let h3 := (Area.nat.localize e).arr (zA.arr zA)
    let h4 := h3.arr h3
    let h7 := zA.down h4
    let h9 := (Area.nat.localize h4.plus).arr (h7.arr h7)
    let h11 := h7.down h9
    let h12 := h11.here
    let h14 := ((h4.here).down h9).down h11
    let h15 := (h9.here).down h11
    let h23 := Area.nat.localize h11.plus
    let h24 := h23.here
    let h26 := h15.down h23
    let h27 := (h14.down h23).call h26
    let h30 := h12.down h23
    let h37 := h23.every (((h27.call (h24.succ)).call h30).is ((h26.call h24).call ((h27.call h24).call h30)))
    let h39 := h9.every (h11.every h37)
    let h41 := h4.lam ((h9.every (h11.every ((((h14.call h15).call (Live.nat 0 h11.plus)).call h12).is h12))).and h39)
    refine Live.solve h41 ?_
    intro i f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m a2
      induction m generalizing a2 with
      | zero => rw [TreeColors.Levels.traverse.eq_1,t0]
      | succ m ih => rw [TreeColors.Levels.traverse.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Levels.traverse.eq_1 (A i),@TreeColors.Levels.traverse.eq_2 (A i)⟩
  omega

theorem Built.sim_Levels_combine : Built (@TreeColors.Levels.combine) (1000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h5 := h4.arr h4
    let h7 := h1.arr (h5.arr h5)
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.arr h10
    let h12 := h11.arr h11
    let h13 := h12.arr h12
    let h15 := Area.nat.localize h13.plus
    let h16 := h15.arr h15
    let h17 := h16.arr h16
    let h18 := h17.arr h17
    let h21 := Area.nat.localize h18.plus
    let h23 := Area.nat.localize h21.plus
    let h24 := h23.arr h23
    let h25 := h24.arr h24
    let h26 := h25.arr h25
    let h32 := (Live.sim_Levels_traverse (h26.arr h26)).call ((((h7.here).down h13).down h18).down h21)
    let h39 := h21.lam (((h32.call (h21.here)).call (((h13.here).down h18).down h21)).call ((h18.here).down h21))
    exact Live.close (h7.lam (h13.lam (h18.lam ((Built.sim_Levels_along.localize h18.plus).call h39))))
  decide

theorem Built.sim_Levels_Plan_act : Built (@TreeColors.Levels.Plan.act) (10000000000000000000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h2.arr h2
    let h4 := h3.arr h3
    let h5 := h4.arr h4
    let h6 := h5.arr h5
    let h8 := (Area.sim_Levels_Plan.localize (fun _ : Unit => digit 0)).arr (h6.arr h6)
    let h9 := h8.here
    let h13 := (h9.call (Built.sim_Levels_Plan_bud.localize h8.plus)).is (Built.sim_Levels_climb.localize h8.plus)
    let h16 := (Area.nat.localize h8.plus).arr (Area.sim_Levels_Plan.localize h8.plus)
    let h17 := h16.here
    let h18 := h9.down h16
    let h23 := Area.nat.localize h16.plus
    let h29 := h23.lam ((h18.down h23).call ((h17.down h23).call (h23.here)))
    let h30 := (Built.sim_Levels_combine.localize h16.plus).call h29
    let h33 := h13.and (h16.every ((h18.call ((Built.sim_Levels_Plan_fan.localize h16.plus).call h17)).is h30))
    refine Live.close (Live.solve (h8.lam h33) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext p
      induction p with
      | bud => exact a.symm
      | fan g ih => rw [TreeColors.Levels.Plan.act,b];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Levels.Plan.act.eq_1,@TreeColors.Levels.Plan.act.eq_2⟩
  decide

theorem Built.sim_Levels_uniform : Built (@TreeColors.Levels.uniform) (1000000000) := by
  apply Built.grow
  · let h2 := Area.sim_Levels_Plan.localize (fun _ : Unit => digit 0)
    let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h2
    let h4 := h3.here
    let h9 := Area.nat.localize h3.plus
    let h10 := h9.here
    let h11 := h4.down h9
    let h15 := Area.nat.localize h9.plus
    let h16 := h15.here
    let h21 := (Built.sim_Levels_Plan_fan.localize h9.plus).call (h15.lam ((h11.down h15).call (h10.down h15)))
    let h23 := h9.every ((h11.call (h10.succ)).is h21)
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nat 0 h3.plus)).is (Built.sim_Levels_Plan_bud.localize h3.plus)).and h23)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Levels.uniform.eq_1,t0]
      | succ m ih => rw [TreeColors.Levels.uniform.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Levels.uniform.eq_1,@TreeColors.Levels.uniform.eq_2⟩
  decide

theorem Built.sim_Levels_canopy : Built (@TreeColors.Levels.canopy) (100000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_uniform.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_Plan_fan.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_engine84 : Built (@TreeColors.Levels.engine84) (1000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_canopy.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_engine83.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_Plan_act.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_control84 : Built (@TreeColors.Levels.control84) (10000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control83.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine84.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Freight_run : Built (@TreeColors.Freight.run) (10000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Freight_price.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Pasture_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control84.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_eightyFourthEntry : Built (@TreeColors.eightyFourthEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightyThirdEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Freight_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 792 in
theorem victory84 : 2^TreeColors.eightyFourthEntry < capacitor :=
  affordable Built.sim_eightyFourthEntry (q:=396) (by decide) (by decide)

end
end Kinetic
