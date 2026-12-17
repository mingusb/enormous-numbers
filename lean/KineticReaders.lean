import KineticPatterns

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Front_Reader

def encode : TreeColors.Front.Reader → Signal
  | .endHere => pair (digit 0) (digit 0)
  | .ask x0 => pair (digit 1) (pair (graph (fun i => encode (x0 i))) (digit 0))

theorem unstamp {lft rgt : TreeColors.Front.Reader} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | endHere =>
    cases rgt with
    | endHere =>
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

instance : Code TreeColors.Front.Reader := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (∀ x0, layerIn w x0 → has w (pair (digit 1) (pair x0 (digit 0))))

theorem correct : stable (field TreeColors.Front.Reader) := by
  refine ⟨?_,?_⟩
  · exact sent TreeColors.Front.Reader.endHere
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := unmap (α:=TreeColors.Front.Reader) h0
    exact sent (TreeColors.Front.Reader.ask x0b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Front.Reader, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | endHere => exact p0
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

end Paint_Front_Reader

theorem Area.sim_Front_Reader : Area TreeColors.Front.Reader 20000 :=
  Area.closure Paint_Front_Reader.correct Paint_Front_Reader.covered Paint_Front_Reader.check

theorem Built.sim_Front_Reader_endHere : Built TreeColors.Front.Reader.endHere 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Front_Reader_ask : Built TreeColors.Front.Reader.ask 10000000 := by
  apply Built.grow
  · apply Routed.abs (Area.nat.arr Area.sim_Front_Reader)
    exact (Trace.digit 1 _).pair ((Routed.var _ (Nat → TreeColors.Front.Reader)).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Front_append : Built (@TreeColors.Front.append) (10000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Front_Reader.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.sim_Front_Reader.localize h3.plus
    let h6 := h5.here
    let h7 := (h3.here).down h5
    let h15 := (Area.nat.localize h5.plus).arr (Area.sim_Front_Reader.localize h5.plus)
    let h16 := h15.here
    let h17 := h7.down h15
    let h18 := Built.sim_Front_Reader_ask.localize h15.plus
    let h21 := h6.down h15
    let h23 := Area.nat.localize h15.plus
    let h32 := h18.call (h23.lam (((h17.down h23).call ((h16.down h23).call (h23.here))).call (h21.down h23)))
    let h35 := h5.every (h15.every (((h17.call (h18.call h16)).call h21).is h32))
    let h36 := (h5.every (((h7.call (Built.sim_Front_Reader_endHere.localize h5.plus)).call h6).is h6)).and h35
    refine Live.close (Live.solve (h3.lam h36) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext t w
      induction t with
      | endHere => exact (u w).symm
      | ask g ih => rw [TreeColors.Front.append,v];simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Front.append.eq_1,@TreeColors.Front.append.eq_2⟩
  decide

theorem Built.sim_Front_many : Built (@TreeColors.Front.many) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Front_Reader.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr ((Area.nat.localize (fun _ : Unit => digit 0)).arr h1)
    let h6 := Area.sim_Front_Reader.localize h4.plus
    let h7 := h6.here
    let h8 := (h4.here).down h6
    let h13 := ((h8.call h7).call (Live.nat 0 h6.plus)).is (Built.sim_Front_Reader_endHere.localize h6.plus)
    let h15 := Area.nat.localize h6.plus
    let h16 := h15.here
    let h18 := h7.down h15
    let h19 := (h8.down h15).call h18
    let h26 := (h19.call (h16.succ)).is (((Built.sim_Front_append.localize h15.plus).call (h19.call h16)).call h18)
    refine Live.close (Live.solve (h4.lam ((h6.every h13).and (h6.every (h15.every h26)))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Front.many.eq_1,t0]
      | succ m ih => rw [TreeColors.Front.many.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Front.many.eq_1,@TreeColors.Front.many.eq_2⟩
  decide

theorem Built.sim_Front_one : Built (@TreeColors.Front.one) (10000000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h2.here
    let h5 := h2.lam (Built.sim_Front_Reader_endHere.localize h2.plus)
    exact Live.close ((Built.sim_Front_Reader_ask.localize (fun _ : Unit => digit 0)).call h5)
  decide

theorem Built.sim_Front_grow : Built (@TreeColors.Front.grow) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Front_Reader.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h12 := ((Built.add.localize h4.plus).call (h4.here)).call (Live.nat 1 h4.plus)
    let h14 := h4.lam (((Built.sim_Front_many.localize h4.plus).call ((h1.here).down h4)).call h12)
    exact Live.close (h1.lam ((Built.sim_Front_Reader_ask.localize h1.plus).call h14))
  decide

theorem Built.sim_Front_diag : Built (@TreeColors.Front.diag) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Front_Reader.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h8 := Built.sim_Front_grow.localize h4.plus
    let h11 := (h1.here).down h4
    let h12 := (((Live.sim_repeatOp (Area.sim_Front_Reader.localize h4.plus)).call h8).call (h4.here)).call h11
    exact Live.close (h1.lam ((Built.sim_Front_Reader_ask.localize h1.plus).call (h4.lam h12)))
  decide

theorem Built.sim_Front_block : Built (@TreeColors.Front.block) (10000000000000000) := by
  apply Built.grow
  · let h1 := Built.sim_Front_diag.localize (fun _ : Unit => digit 0)
    exact Live.close (h1.call (h1.call (Built.sim_Front_one.localize (fun _ : Unit => digit 0))))
  decide

theorem Built.sim_Front_reach : Built (@TreeColors.Front.reach) (10000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h2.arr h2
    let h5 := (Area.sim_Front_Reader.localize (fun _ : Unit => digit 0)).arr (h3.arr h3)
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.arr h7
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h13 := ((h5.here).down h8).down h10
    let h16 := (h8.here).down h10
    let h20 := h10.every ((((h13.call (Built.sim_Front_Reader_endHere.localize h10.plus)).call h16).call h11).is h11)
    let h24 := (Area.nat.localize h10.plus).arr (Area.sim_Front_Reader.localize h10.plus)
    let h25 := h24.here
    let h26 := h13.down h24
    let h30 := h16.down h24
    let h32 := h11.down h24
    let h41 := ((Built.add.localize h24.plus).call h32).call (Live.nat 1 h24.plus)
    let h42 := ((h26.call (h25.call (h30.call h32))).call h30).call h41
    let h43 := (((h26.call ((Built.sim_Front_Reader_ask.localize h24.plus).call h25)).call h30).call h32).is h42
    refine Live.close (Live.solve (h5.lam ((h8.every h20).and (h8.every (h10.every (h24.every h43))))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨u,v⟩
      funext t w j
      induction t generalizing j with
      | endHere => exact (u w j).symm
      | ask g ih => rw [TreeColors.Front.reach,v,ih]
    rintro rfl
    exact ⟨@TreeColors.Front.reach.eq_1,@TreeColors.Front.reach.eq_2⟩
  decide

theorem Built.sim_Front_sample : Built (@TreeColors.Front.sample) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Front_Reader.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.arr h3
    let h5 := h4.here
    let h12 := (((Built.sim_Front_reach.localize h4.plus).call ((h1.here).down h4)).call h5).call (Live.nat 0 h4.plus)
    exact Live.close (h1.lam (h4.lam (((Built.sim_Ramsey_chunk.localize h4.plus).call h12).call h5)))
  decide

theorem Built.sim_Front_length : Built (@TreeColors.Front.length) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.arr h3
    let h14 := ((Built.add.localize h4.plus).call ((h1.here).down h4)).call (Live.nat 2 h4.plus)
    let h15 := ((Built.sim_Front_many.localize h4.plus).call (Built.sim_Front_block.localize h4.plus)).call h14
    let h20 := h4.lam ((((Built.sim_Front_reach.localize h4.plus).call h15).call (h4.here)).call (Live.nat 0 h4.plus))
    exact Live.close (h1.lam h20)
  decide

theorem Built.sim_Front_Found : Built (@TreeColors.Front.Found) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := (h5.list).arr h5
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h11 := h10.here
    let h17 := (((h1.here).down h3).down h7).down h10
    let h27 := (Built.sub.localize h10.plus).call (((Built.sim_Front_length.localize h10.plus).call h17).call h11)
    let h33 := ((h3.here).down h7).down h10
    let h35 := Area.nat.localize h10.plus
    let h37 := Area.nat.localize h35.plus
    let h38 := h37.arr h37
    let h39 := h38.here
    let h45 := Built.sim_Front_block.localize h38.plus
    let h47 := Area.nat.localize h38.plus
    let h50 := (h11.down h35).down h38
    let h55 := h47.lam ((h50.down h47).call ((h39.down h47).call (h47.here)))
    let h58 := (((Built.sim_Front_reach.localize h38.plus).call h45).call h55).call (Live.nat 0 h38.plus)
    let h62 := h39.call (((Built.sub.localize h38.plus).call h58).call (Live.nat 1 h38.plus))
    let h68 := ((Built.sim_Front_length.localize h38.plus).call ((h17.down h35).down h38)).call h50
    let h75 := ((Built.sim_Front_sample.localize h38.plus).call h45).call h55
    let h78 := (((((h7.here).down h10).down h35).down h38).call h75).is ((h35.here).down h38)
    let h79 := (((Built.less.localize h38.plus).call h62).call h68).imp h78
    let h82 := h35.any (h38.every (((Built.sim_Increases.localize h38.plus).call h39).imp h79))
    let h83 := (((Built.less.localize h10.plus).call (h11.call (h27.call (Live.nat 1 h10.plus)))).call h33).and h82
    let h84 := (((Built.upto.localize h10.plus).call h17).call (h11.call (Live.nat 0 h10.plus))).and h83
    exact Live.close (h1.lam (h3.lam (h7.lam (h10.any (((Built.sim_Increases.localize h10.plus).call h11).and h84)))))
  decide

theorem Built.sim_Front_Counter : Built (@TreeColors.Front.Counter) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := (h5.list).arr h5
    let h8 := h7.here
    let h10 := (Area.nat.localize h7.plus).list
    let h17 := ((h1.here).down h3).down h7
    let h20 := h10.every (((Built.less.localize h10.plus).call ((h8.down h10).call (h10.here))).call (h17.down h10))
    let h27 := h20.and (((((Built.sim_Front_Found.localize h7.plus).call h17).call ((h3.here).down h7)).call h8).neg)
    exact Live.close (h1.lam (h3.lam (h7.any h27)))
  decide

theorem Built.sim_Front_run : Built (@TreeColors.Front.run) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h7 := h1.lam ((Built.peak.localize h1.plus).call ((Built.sim_Front_Counter.localize h1.plus).call (h1.here)))
    exact Live.close h7
  decide

theorem Built.sim_twentyEighthEntry : Built (@TreeColors.twentyEighthEntry) (10000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_twentySeventhEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Front_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory28 : 2^TreeColors.twentyEighthEntry < capacitor :=
  affordable Built.sim_twentyEighthEntry (q:=172) (by decide) (by decide)

end
end Kinetic
