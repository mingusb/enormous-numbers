import KineticModes

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Stacks_unpack : Built (@TreeColors.Stacks.unpack) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.prod h1)
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h9 := (h3.here).down h5
    let h12 := h6.down h7
    let h16 := Area.nat.localize h7.plus
    let h19 := ((Live.paired h16 h16).call h12).call h8
    let h21 := h7.every (((h9.down h7).call (((Built.sim_Alphabet_pair.localize h7.plus).call h12).call h8)).is h19)
    let h29 := (((Built.sim_Alphabet_pair.localize h16.plus).call (h8.down h16)).call (h16.here)).is (h12.down h16)
    let h35 := Live.nat 0 h5.plus
    let h39 := (h7.every (h16.every (h29.neg))).imp ((h9.call h6).is (((Live.paired h7 h7).call h35).call h35))
    refine Live.close (Live.solve (h3.lam ((h5.every h21).and (h5.every h39))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨h,k⟩
      funext n
      by_cases x : ∃ z : Nat × Nat, TreeColors.Alphabet.pair z.1 z.2 = n
      · obtain ⟨⟨a,b⟩,rfl⟩ := x
        exact (TreeColors.Stacks.packed _ _).trans (h a b).symm
      rw [TreeColors.Stacks.unpack,dite_eq_right x]
      exact (k n (fun a b e => x ⟨(a,b),e⟩)).symm
    rintro rfl
    refine ⟨TreeColors.Stacks.packed,fun n h => ?_⟩
    unfold TreeColors.Stacks.unpack
    exact dite_eq_right (by rintro ⟨⟨a,b⟩,e⟩;exact h a b e)
  decide

theorem Built.sim_Stacks_Spaced : Built (@TreeColors.Stacks.Spaced) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h6 := Area.nat.localize h4.plus
    let h10 := h6.arr ((h6.list).arr (Area.prop.localize h4.plus))
    let h11 := h10.here
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h14 := h11.down h12
    let h16 := Area.nat.localize h12.plus
    let h21 := Area.nat.localize h16.plus
    let h24 := (Area.nat.localize h21.plus).list
    let h25 := h24.here
    let h29 := ((h13.down h16).down h21).down h24
    let h32 := ((h16.here).down h21).down h24
    let h37 := (h21.here).down h24
    let h41 := ((h14.down h16).down h21).down h24
    let h53 := ((Built.sim_Alphabet_pair.localize h24.plus).call h32).call h37
    let h56 := (h41.call h29).call (((Live.cons (Area.nat.localize h24.plus)).call h53).call h25)
    let h57 := ((h41.call (((Built.add.localize h24.plus).call h32).call (Live.nat 1 h24.plus))).call h25).imp h56
    let h58 := (((Built.less.localize h24.plus).call (Live.nat 0 h24.plus)).call h37).imp h57
    let h62 := h16.every (h21.every (h24.every ((((Built.upto.localize h24.plus).call h29).call h32).imp h58)))
    let h69 := (h12.every h62).imp ((h11.call (((h1.here).down h4).down h10)).call ((h4.here).down h10))
    refine Live.close (Live.congr (h1.lam (h4.lam (h10.every ((h12.every ((h14.call h13).call (Live.nil h16))).imp h69)))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Stacks.Spaced) (@TreeColors.Stacks.Spaced.nil) (@TreeColors.Stacks.Spaced.cons)
    intro m r h0 h1
    induction m with
    | @nil x0 => exact h0 x0
    | @cons x0 x1 x2 x3 x4 x5 _x6 ih0 => exact h1 x0 x1 x2 x3 x4 x5 ih0
  decide

theorem Built.sim_Stacks_edge : Built (@TreeColors.Stacks.edge) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (h1.list).arr h1
    let h4 := h3.here
    let h5 := Area.nat.localize h3.plus
    let h12 := (Area.nat.localize h5.plus).list
    let h13 := h12.here
    let h15 := (h4.down h5).down h12
    let h16 := Area.nat.localize h12.plus
    let h18 := (h5.here).down h12
    let h26 := (Live.fst h16 h16).call ((Built.sim_Stacks_unpack.localize h12.plus).call h18)
    let h29 := ((Built.max.localize h12.plus).call h26).call (h15.call h13)
    let h32 := h5.every (h12.every ((h15.call (((Live.cons h16).call h18).call h13)).is h29))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nil h5)).is (Live.nat 0 h3.plus)).and h32)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext w
      induction w with
      | nil => exact u.symm
      | cons a w ih => rw [TreeColors.Stacks.edge,v,ih]
    rintro rfl
    exact ⟨@TreeColors.Stacks.edge.eq_1,@TreeColors.Stacks.edge.eq_2⟩
  decide

theorem Built.sim_Stacks_high : Built (@TreeColors.Stacks.high) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (h1.list).arr h1
    let h4 := h3.here
    let h5 := Area.nat.localize h3.plus
    let h12 := (Area.nat.localize h5.plus).list
    let h13 := h12.here
    let h15 := (h4.down h5).down h12
    let h16 := Area.nat.localize h12.plus
    let h18 := (h5.here).down h12
    let h26 := (Live.snd h16 h16).call ((Built.sim_Stacks_unpack.localize h12.plus).call h18)
    let h29 := ((Built.max.localize h12.plus).call h26).call (h15.call h13)
    let h32 := h5.every (h12.every ((h15.call (((Live.cons h16).call h18).call h13)).is h29))
    refine Live.close (Live.solve (h3.lam (((h4.call (Live.nil h5)).is (Live.nat 0 h3.plus)).and h32)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext w
      induction w with
      | nil => exact u.symm
      | cons a w ih => rw [TreeColors.Stacks.high,v,ih]
    rintro rfl
    exact ⟨@TreeColors.Stacks.high.eq_1,@TreeColors.Stacks.high.eq_2⟩
  decide

theorem Built.sim_Stacks_block : Built (@TreeColors.Stacks.block) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := (Area.nat.localize h3.plus).list
    let h7 := h6.here
    let h16 := ((Built.sim_Stacks_high.localize h6.plus).call h7).is (((h1.here).down h3).down h6)
    let h18 := h6.lam ((((Built.sim_Stacks_Spaced.localize h6.plus).call ((h3.here).down h6)).call h7).and h16)
    exact Live.close (h1.lam (h3.lam h18))
  decide

theorem Built.sim_Stacks_fall : Built (@TreeColors.Stacks.fall) (1000000000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h4 := Area.nat.localize h2.plus
    let h8 := Area.nat.localize h4.plus
    let h11 := (Built.sim_Stacks_unpack.localize h4.plus).call (h4.here)
    let h12 := (Live.snd h8 h8).call h11
    let h14 := Live.nat 1 h4.plus
    let h16 := Live.nil h8
    let h24 := ((Built.sub.localize h4.plus).call h12).call h14
    let h25 := ((Built.sim_Alphabet_pair.localize h4.plus).call ((Live.fst h8 h8).call h11)).call h24
    let h28 := (((Built.upto.localize h4.plus).call h12).call h14).ite h16 (((Live.cons h8).call h25).call h16)
    exact Live.close (h2.lam (((Live.flatMap h4 h4).call (h4.lam h28)).call (h2.here)))
  decide

theorem Built.sim_Stacks_slide : Built (@TreeColors.Stacks.slide) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := (Area.nat.localize h3.plus).list
    let h8 := (h3.here).down h6
    let h11 := Area.nat.localize h6.plus
    let h21 := ((Built.sub.localize h6.plus).call (((h1.here).down h3).down h6)).call h8
    let h22 := ((Live.sim_repeatOp (h11.list)).call (Built.sim_Stacks_fall.localize h6.plus)).call h21
    exact Live.close (h1.lam (h3.lam (h6.lam ((h8.is (Live.nat 0 h6.plus)).ite (Live.nil h11) (h22.call (h6.here))))))
  decide

theorem Built.sim_Stacks_deal : Built (@TreeColors.Stacks.deal) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h6 := Area.nat.localize h4.plus
    let h9 := (h6.prod (h6.list)).list
    let h11 := Area.nat.localize h9.plus
    let h13 := h11.prod (h11.list)
    let h16 := Area.nat.localize h13.plus
    let h20 := h16.here
    let h21 := Area.nat.localize h16.plus
    let h22 := h21.list
    let h26 := (h13.here).down h16
    let h29 := ((Built.max.localize h16.plus).call ((Live.fst h21 h22).call h26)).call h20
    let h38 := (((h1.here).down h4).down h9).down h13
    let h44 := (((h4.here).down h9).down h13).down h16
    let h45 := (((Built.sim_Stacks_slide.localize h16.plus).call (h38.down h16)).call h20).call h44
    let h47 := ((Live.paired h21 h22).call h29).call (((Live.append h21).call ((Live.snd h21 h22).call h26)).call h45)
    let h54 := ((Built.add.localize h13.plus).call h38).call (Live.nat 1 h13.plus)
    let h55 := (Built.range.localize h13.plus).call h54
    let h57 := h13.lam (((Live.map h16 (h16.prod (h16.list))).call (h16.lam h47)).call h55)
    exact Live.close (h1.lam (h4.lam (h9.lam (((Live.flatMap h13 h13).call h57).call (h9.here)))))
  decide

theorem Built.sim_Stacks_hand : Built (@TreeColors.Stacks.hand) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.list
    let h8 := h1.arr ((h1.arr h2).arr (h1.arr ((h1.prod h2).list)))
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h14 := h12.arr (h12.list)
    let h15 := h14.here
    let h17 := ((h8.here).down h10).down h14
    let h18 := (h10.here).down h14
    let h21 := Live.nat 0 h14.plus
    let h23 := Area.nat.localize h14.plus
    let h24 := h23.list
    let h25 := h23.prod h24
    let h33 := ((Live.cons h25).call (((Live.paired h23 h24).call h21).call (Live.nil h23))).call (Live.nil h25)
    let h37 := h23.here
    let h39 := h18.down h23
    let h41 := h15.down h23
    let h42 := ((h17.down h23).call h39).call h41
    let h50 := (((Built.sim_Stacks_deal.localize h23.plus).call h39).call (h41.call h37)).call (h42.call h37)
    let h54 := h10.every (h14.every (h23.every ((h42.call (h37.succ)).is h50)))
    refine Live.close (Live.solve (h8.lam ((h10.every (h14.every ((((h17.call h18).call h15).call h21).is h33))).and h54)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 m
      induction m with
      | zero => rw [TreeColors.Stacks.hand.eq_1,t0]
      | succ m ih => rw [TreeColors.Stacks.hand.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Stacks.hand.eq_1,@TreeColors.Stacks.hand.eq_2⟩
  decide

theorem Built.sim_Stacks_fence : Built (@TreeColors.Stacks.fence) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr ((h1.arr (h1.list)).arr (h1.arr h1))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := h10.arr (h10.list)
    let h13 := h12.here
    let h15 := ((h6.here).down h8).down h12
    let h16 := (h8.here).down h12
    let h24 := Area.nat.localize h12.plus
    let h25 := h24.here
    let h29 := h13.down h24
    let h37 := (Built.add.localize h24.plus).call ((Built.sim_Stacks_edge.localize h24.plus).call (h29.call h25))
    let h40 := ((((h15.down h24).call (h16.down h24)).call h29).call (h25.succ)).is (h37.call (Live.nat 1 h24.plus))
    let h43 := h8.every (h12.every (h24.every h40))
    let h45 := h6.lam ((h8.every (h12.every ((((h15.call h16).call h13).call (Live.nat 0 h12.plus)).is h16))).and h43)
    refine Live.close (Live.solve h45 ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 m
      induction m with
      | zero => rw [TreeColors.Stacks.fence.eq_1,t0]
      | succ m ih => rw [TreeColors.Stacks.fence.eq_2,t1]
    rintro rfl
    exact ⟨@TreeColors.Stacks.fence.eq_1,@TreeColors.Stacks.fence.eq_2⟩
  decide

theorem Built.sim_FiniteDye_Bad : Built (@TreeColors.FiniteDye.Bad) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h8 := h3.arr (((h3.list).arr h3).arr (Area.prop.localize h1.plus))
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h14 := (h12.list).arr h12
    let h15 := h14.here
    let h17 := (Area.nat.localize h14.plus).list
    let h26 := ((((h1.here).down h8).down h10).down h14).down h17
    let h34 := (((((h8.here).down h10).down h14).call ((h10.here).down h14)).call h15).neg
    let h35 := (h17.every (((Built.less.localize h17.plus).call ((h15.down h17).call (h17.here))).call h26)).and h34
    exact Live.close (h1.lam (h8.lam (h10.lam (h14.any h35))))
  decide

theorem Built.sim_Stacks_Chain : Built (@TreeColors.Stacks.Chain) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := h5.arr (h5.list)
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.here
    let h20 := (h7.here).down h9
    let h22 := (((Built.sim_Stacks_fence.localize h9.plus).call (((h3.here).down h7).down h9)).call h20).call h10
    let h23 := ((Built.sim_Stacks_block.localize h9.plus).call ((((h1.here).down h3).down h7).down h9)).call h22
    exact Live.close (h1.lam (h3.lam (h7.lam (h9.every (h23.call (h20.call h10))))))
  decide

theorem Built.sim_Stacks_span : Built (@TreeColors.Stacks.span) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := h3.arr (h3.list)
    let h10 := Area.nat.localize h5.plus
    let h16 := h10.lam ((Built.sim_Stacks_edge.localize h10.plus).call (((h5.here).down h10).call (h10.here)))
    exact Live.close (h1.lam (h5.lam (((Built.sim_Front_length.localize h5.plus).call ((h1.here).down h5)).call h16)))
  decide

theorem Built.sim_Stacks_Found : Built (@TreeColors.Stacks.Found) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := (h5.list).arr h5
    let h9 := Area.nat.localize h7.plus
    let h11 := h9.arr (h9.list)
    let h12 := h11.here
    let h16 := (((h1.here).down h3).down h7).down h11
    let h25 := h12.call (((Built.sim_Stacks_span.localize h11.plus).call h16).call h12)
    let h29 := ((h3.here).down h7).down h11
    let h30 := ((Built.less.localize h11.plus).call ((Built.sim_Stacks_edge.localize h11.plus).call h25)).call h29
    let h31 := Area.nat.localize h11.plus
    let h32 := h31.arr h31
    let h34 := Area.nat.localize h32.plus
    let h36 := h34.prod (h34.list)
    let h37 := h36.here
    let h38 := Area.nat.localize h36.plus
    let h39 := h38.list
    let h44 := (h16.down h32).down h36
    let h47 := (h12.down h32).down h36
    let h53 := (Built.add.localize h36.plus).call (((Built.sim_Stacks_span.localize h36.plus).call h44).call h47)
    let h56 := (((Built.sim_Stacks_hand.localize h36.plus).call h44).call h47).call (h53.call (Live.nat 1 h36.plus))
    let h68 := ((h32.here).down h36).call ((Live.fst h38 h39).call h37)
    let h69 := (((((h7.here).down h11).down h32).down h36).call ((Live.snd h38 h39).call h37)).is h68
    let h73 := h30.and (h32.any (h36.every ((((Live.mem (h38.prod h39)).call h56).call h37).imp h69)))
    let h76 := h7.lam (h11.any (((((Built.sim_Stacks_Chain.localize h11.plus).call h16).call h16).call h12).and h73))
    exact Live.close (h1.lam (h3.lam h76))
  decide

theorem Built.sim_Stacks_run : Built (@TreeColors.Stacks.run) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h7 := (Built.sim_Stacks_Found.localize h1.plus).call h2
    let h9 := (Built.peak.localize h1.plus).call (((Built.sim_FiniteDye_Bad.localize h1.plus).call h2).call h7)
    exact Live.close (h1.lam h9)
  decide

theorem Built.sim_fortyFirstEntry : Built (@TreeColors.fortyFirstEntry) (100000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fortiethEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Stacks_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory41 : 2^TreeColors.fortyFirstEntry < capacitor :=
  affordable Built.sim_fortyFirstEntry (q:=224) (by decide) (by decide)

end
end Kinetic
