import KineticIdentities

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

def itemAt (A : Type) (l : List A) (i : Nat) := l[i]?
theorem Live.lookup {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => itemAt (A i)) (1000000*u0 + 1000000) := by
  apply Live.bump
  · let h5 := (zA.list).arr ((Area.nat.localize e).arr (zA.option))
    let h6 := h5.here
    let h7 := Area.nat.localize h5.plus
    let h10 := zA.down h5
    let h11 := h10.down h7
    let h19 := h10.down h10
    let h20 := h19.list
    let h21 := h20.here
    let h23 := (h6.down h10).down h20
    let h24 := h19.down h20
    let h26 := (h10.here).down h20
    let h33 := (Live.some h24).call h26
    let h35 := h20.every (((h23.call (((Live.cons h24).call h26).call h21)).call (Live.nat 0 h20.plus)).is h33)
    let h37 := Area.nat.localize h20.plus
    let h38 := h37.here
    let h39 := h23.down h37
    let h44 := h21.down h37
    let h50 := (h39.call h44).call h38
    let h51 := ((h39.call (((Live.cons (h24.down h37)).call (h26.down h37)).call h44)).call (h38.succ)).is h50
    let h55 := (h10.every h35).and (h10.every (h20.every (h37.every h51)))
    refine Live.solve (h5.lam ((h7.every ((((h6.down h7).call (Live.nil h11)).call (h7.here)).is (Live.none h11))).and h55)) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t,s⟩
      funext l n
      induction l generalizing n with
      | nil => exact (b n).symm
      | cons x l ih =>
        cases n with
        | zero => exact (t x l).symm
        | succ n => rw [s];exact ih n
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  omega

theorem Live.getList {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.getD (A i)) (10000000*u0 + 10000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h3 := Area.nat.localize h1.plus
    let h6 := (zA.down h1).down h3
    let h8 := h6.down h6
    let h16 := (Live.getD h8).call (((Live.lookup h8).call (((h1.here).down h3).down h6)).call ((h3.here).down h6))
    exact (h1.lam (h3.lam (h6.lam (h16.call (h6.here)))))
  omega

theorem Built.sim_Intervals_answer : Built (@TreeColors.Intervals.answer) (10000000000) := by
  apply Built.grow
  · let h2 := (Area.bool.localize (fun _ : Unit => digit 0)).list
    let h5 := h2.arr (h2.arr (Area.prop.localize (fun _ : Unit => digit 0)))
    let h8 := (Area.bool.localize h5.plus).list
    let h11 := (Area.bool.localize h8.plus).list
    let h14 := (Area.bool.localize h11.plus).list
    let h16 := Area.bool.localize h14.plus
    let h19 := (Area.bool.localize h16.plus).list
    let h20 := h19.here
    let h25 := Area.bool.localize h19.plus
    let h28 := ((h14.here).down h16).down h19
    let h31 := (h16.here).down h19
    let h34 := ((Live.append h25).call h28).call (((Live.cons h25).call h31).call h20)
    let h36 := h25.list
    let h39 := (Area.bool.localize h36.plus).list
    let h40 := h39.here
    let h46 := Area.bool.localize h39.plus
    let h48 := (h36.here).down h39
    let h55 := ((Live.append h46).call h48).call (((Live.cons h46).call ((h31.down h36).down h39)).call h40)
    let h63 := (((((((h5.here).down h8).down h11).down h14).down h16).down h19).down h36).down h39
    let h72 := ((h63.call ((h28.down h36).down h39)).call h48).and ((h63.call ((h20.down h36).down h39)).call h40)
    let h75 := h36.any (h39.any ((((((((h11.here).down h14).down h16).down h19).down h36).down h39).is h55).and h72))
    let h78 := h16.every (h19.every (((((((h8.here).down h11).down h14).down h16).down h19).is h34).imp h75))
    exact Live.close (h5.lam (h8.lam (h11.lam (h14.every h78))))
  decide

theorem Built.sim_Intervals_same : Built (@TreeColors.Intervals.same) (100000000000) := by
  apply Built.grow
  · let h3 := (Area.bool.localize (fun _ : Unit => digit 0)).list
    let h6 := h3.arr (h3.arr (Area.prop.localize (fun _ : Unit => digit 0)))
    let h7 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h6
    let h8 := h7.here
    let h12 := (Area.bool.localize h7.plus).list
    let h13 := h12.here
    let h15 := (Area.bool.localize h12.plus).list
    let h16 := h15.here
    let h21 := Area.nat.localize h7.plus
    let h22 := h21.here
    let h23 := h8.down h21
    let h27 := (Area.bool.localize h21.plus).list
    let h30 := (Area.bool.localize h27.plus).list
    let h31 := h30.here
    let h37 := ((h23.down h27).down h30).call ((h22.down h27).down h30)
    let h38 := (Built.sim_Intervals_answer.localize h30.plus).call h37
    let h39 := (h27.here).down h30
    let h47 := (h23.call (h22.succ)).is (h27.lam (h30.lam (((h38.call h39).call h31).and ((h38.call h31).call h39))))
    let h49 := ((h8.call (Live.nat 0 h7.plus)).is (h12.lam (h15.lam (Live.yes h15.plus)))).and (h21.every h47)
    refine Live.close (Live.solve (h7.lam h49) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m
      induction m with
      | zero => rw [TreeColors.Intervals.same.eq_1,t0]
      | succ m ih => rw [TreeColors.Intervals.same.eq_2,t1];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Intervals.same.eq_1,@TreeColors.Intervals.same.eq_2⟩
  decide

theorem Built.sim_Intervals_pad : Built (@TreeColors.Intervals.pad) (10000000000000000) := by
  apply Built.grow
  · let h2 := (Area.bool.localize (fun _ : Unit => digit 0)).list
    let h4 := Area.nat.localize h2.plus
    let h11 := Built.b0.localize h4.plus
    let h12 := (((Live.getList (Area.bool.localize h4.plus)).call ((h2.here).down h4)).call (h4.here)).call h11
    exact Live.close (h2.lam (h4.lam h12))
  decide

theorem Built.sim_Intervals_Enough : Built (@TreeColors.Intervals.Enough) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := Area.bool.localize h3.plus
    let h8 := ((Area.nat.localize h3.plus).arr h6).arr h6
    let h9 := h8.here
    let h16 := (Area.bool.localize h8.plus).list
    let h19 := (Area.bool.localize h16.plus).list
    let h20 := h19.here
    let h26 := (h16.here).down h19
    let h27 := ((Built.sim_Intervals_same.localize h19.plus).call ((((h3.here).down h8).down h16).down h19)).call h26
    let h30 := (h9.down h16).down h19
    let h31 := Built.sim_Intervals_pad.localize h19.plus
    let h39 := h16.every (h19.every ((h27.call h20).imp ((h30.call (h31.call h26)).is (h30.call (h31.call h20)))))
    let h40 := (((Built.sim_Suite_Allowed.localize h8.plus).call (((h1.here).down h3).down h8)).call h9).imp h39
    exact Live.close (h1.lam (h3.lam (h8.every h40)))
  decide

theorem Built.sim_Intervals_depth : Built (@TreeColors.Intervals.depth) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Built.mini.localize h1.plus).call ((Built.sim_Intervals_Enough.localize h1.plus).call (h1.here))
    exact Live.close (h1.lam h6)
  decide

theorem Built.sim_Receipts_hits : Built (@TreeColors.Receipts.hits) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (Area.bool.localize (fun _ : Unit => digit 0))
    let h6 := h1.arr (h3.arr (h3.arr h1))
    let h10 := (Area.nat.localize h6.plus).arr (Area.bool.localize h6.plus)
    let h14 := (Area.nat.localize h10.plus).arr (Area.bool.localize h10.plus)
    let h15 := h14.here
    let h17 := ((h6.here).down h10).down h14
    let h18 := Live.nat 0 h14.plus
    let h20 := (h10.here).down h14
    let h26 := Area.nat.localize h14.plus
    let h27 := h26.here
    let h28 := h17.down h26
    let h31 := h20.down h26
    let h33 := h15.down h26
    let h38 := Live.nat 0 h26.plus
    let h42 := ((Built.conjunction.localize h26.plus).call (h31.call h38)).call (h33.call h38)
    let h46 := Area.nat.localize h26.plus
    let h52 := ((Built.add.localize h46.plus).call (h46.here)).call (Live.nat 1 h46.plus)
    let h59 := ((h28.call h27).call (h46.lam ((h31.down h46).call h52))).call (h46.lam ((h33.down h46).call h52))
    let h60 := ((Built.add.localize h26.plus).call ((Built.toNat.localize h26.plus).call h42)).call h59
    let h64 := h10.every (h14.every (h26.every ((((h28.call (h27.succ)).call h31).call h33).is h60)))
    refine Live.close (Live.solve (h6.lam ((h10.every (h14.every ((((h17.call h18).call h20).call h15).is h18))).and h64)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m a1 a2
      induction m generalizing a1 a2 with
      | zero => rw [TreeColors.Receipts.hits.eq_1,t0]
      | succ m ih => rw [TreeColors.Receipts.hits.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Receipts.hits.eq_1,@TreeColors.Receipts.hits.eq_2⟩
  decide

theorem Built.sim_Receipts_accepts : Built (@TreeColors.Receipts.accepts) (1000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.bool.localize (fun _ : Unit => digit 0))
    let h5 := h3.arr (Area.prop.localize (fun _ : Unit => digit 0))
    let h6 := h5.prod h5
    let h10 := (Area.nat.localize h6.plus).arr (Area.bool.localize h6.plus)
    let h14 := (Area.nat.localize h10.plus).arr (Area.bool.localize h10.plus)
    let h20 := ((Area.nat.localize h14.plus).arr (Area.bool.localize h14.plus)).arr (Area.prop.localize h14.plus)
    let h23 := ((h6.here).down h10).down h14
    let h29 := ((Live.snd h20 h20).call h23).call (h14.here)
    exact Live.close (h6.lam (h10.lam (h14.lam ((((Live.fst h20 h20).call h23).call ((h10.here).down h14)).and h29))))
  decide

theorem Built.sim_Receipts_safe : Built (@TreeColors.Receipts.safe) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := ((Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)).arr (Area.prop.localize h1.plus)
    let h8 := h7.prod h7
    let h12 := (Area.nat.localize h8.plus).arr (Area.bool.localize h8.plus)
    let h16 := (Area.nat.localize h12.plus).arr (Area.bool.localize h12.plus)
    let h17 := h16.here
    let h22 := (h12.here).down h16
    let h23 := ((Built.sim_Receipts_accepts.localize h16.plus).call (((h8.here).down h12).down h16)).call h22
    let h30 := ((Built.sim_Receipts_hits.localize h16.plus).call ((((h1.here).down h8).down h12).down h16)).call h22
    let h38 := h8.lam (h12.every (h16.every ((h23.call h17).imp (((h30.call h17).is (Live.nat 1 h16.plus)).neg))))
    exact Live.close (h1.lam h38)
  decide

theorem Built.sim_Receipts_cover : Built (@TreeColors.Receipts.cover) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := ((Area.nat.localize h1.plus).arr (Area.bool.localize h1.plus)).arr (Area.prop.localize h1.plus)
    let h9 := (h7.prod h7).list
    let h10 := h9.here
    let h13 := (Area.nat.localize h9.plus).arr (Area.bool.localize h9.plus)
    let h15 := h13.arr (Area.prop.localize h9.plus)
    let h16 := h15.prod h15
    let h17 := h16.here
    let h22 := ((Area.nat.localize h16.plus).arr (Area.bool.localize h16.plus)).arr (Area.prop.localize h16.plus)
    let h29 := (h1.here).down h9
    let h32 := ((Built.sim_Receipts_safe.localize h16.plus).call (h29.down h16)).call h17
    let h38 := (Area.nat.localize h13.plus).arr (Area.bool.localize h13.plus)
    let h39 := h38.here
    let h44 := (h13.here).down h38
    let h46 := (((Built.sim_Receipts_hits.localize h38.plus).call ((h29.down h13).down h38)).call h44).call h39
    let h53 := ((Area.nat.localize h38.plus).arr (Area.bool.localize h38.plus)).arr (Area.prop.localize h38.plus)
    let h54 := h53.prod h53
    let h55 := h54.here
    let h60 := ((Area.nat.localize h54.plus).arr (Area.bool.localize h54.plus)).arr (Area.prop.localize h54.plus)
    let h73 := (((Built.sim_Receipts_accepts.localize h54.plus).call h55).call (h44.down h54)).call (h39.down h54)
    let h75 := h54.any ((((Live.mem (h60.prod h60)).call (((h10.down h13).down h38).down h54)).call h55).and h73)
    let h78 := h13.every (h38.every ((h46.is (Live.nat 0 h38.plus)).imp h75))
    let h80 := h9.lam ((h16.every ((((Live.mem (h22.prod h22)).call (h10.down h16)).call h17).imp h32)).and h78)
    exact Live.close (h1.lam h80)
  decide

theorem Built.sim_Receipts_cost : Built (@TreeColors.Receipts.cost) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h10 := ((Area.nat.localize h4.plus).arr (Area.bool.localize h4.plus)).arr (Area.prop.localize h4.plus)
    let h12 := (h10.prod h10).list
    let h13 := h12.here
    let h23 := ((Area.nat.localize h12.plus).arr (Area.bool.localize h12.plus)).arr (Area.prop.localize h12.plus)
    let h28 := ((Live.length (h23.prod h23)).call h13).is ((h4.here).down h12)
    let h29 := (((Built.sim_Receipts_cover.localize h12.plus).call (((h1.here).down h4).down h12)).call h13).and h28
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call (h4.lam (h12.any h29))))
  decide

theorem Built.sim_fortyFourthEntry : Built (@TreeColors.fortyFourthEntry) (100000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fortyThirdEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Intervals_depth.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_fortyFifthEntry : Built (@TreeColors.fortyFifthEntry) (1000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h3 := Built.sim_fortyFourthEntry.localize (fun _ : Unit => digit 0)
    let h4 := (Built.sim_Reactor_total.localize (fun _ : Unit => digit 0)).call h3
    exact Live.close ((Built.sim_Receipts_cost.localize (fun _ : Unit => digit 0)).call h4)
  decide

theorem victory45 : 2^TreeColors.fortyFifthEntry < capacitor :=
  affordable Built.sim_fortyFifthEntry (q:=240) (by decide) (by decide)

end
end Kinetic
