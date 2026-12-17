import KineticRelabel

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Identity_Tag

def encode : TreeColors.Identity.Tag → Signal
  | .work x0 => pair (digit 0) (pair (send x0) (digit 0))
  | .ready => pair (digit 1) (digit 0)
  | .sweep => pair (digit 2) (digit 0)
  | .halt => pair (digit 3) (digit 0)

theorem unstamp {lft rgt : TreeColors.Identity.Tag} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | work x0 =>
    cases rgt with
    | work x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | ready =>
    cases rgt with
    | ready =>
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
  | halt =>
    cases rgt with
    | halt =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Identity.Tag := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0, has (field Nat) x0 → has w (pair (digit 0) (pair x0 (digit 0)))) ∧
  (has w (pair (digit 1) (digit 0))) ∧
  (has w (pair (digit 2) (digit 0))) ∧
  (has w (pair (digit 3) (digit 0)))

theorem correct : stable (field TreeColors.Identity.Tag) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (TreeColors.Identity.Tag.work x0b)
  · exact sent TreeColors.Identity.Tag.ready
  · exact sent TreeColors.Identity.Tag.sweep
  · exact sent TreeColors.Identity.Tag.halt

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Identity.Tag, has w (send val) := by
  rintro w ⟨p0,p1,p2,p3⟩ val
  induction val with
  | work x0 => exact p0 _ (sent x0)
  | ready => exact p1
  | sweep => exact p2
  | halt => exact p3

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h3 := Trace.input (fun s : Signal => s)
    let h5 := h3.pair (Trace.zero (extend (fun s : Signal => s)))
    let h8 := (Area.nat.trace (extend (fun s : Signal => s))).inside h3
    let h10 := (h8.ifThen ((h1.relay).inside ((Trace.digit 0 (extend (fun s : Signal => s))).pair h5))).forallWire
    let h11 := Trace.zero (fun s : Signal => s)
    let h17 := h1.inside ((Trace.digit 3 (fun s : Signal => s)).pair h11)
    let h18 := (h1.inside ((Trace.digit 2 (fun s : Signal => s)).pair h11)).both h17
    exact (h10.both ((h1.inside ((Trace.digit 1 (fun s : Signal => s)).pair h11)).both h18))
  decide

end Paint_Identity_Tag

theorem Area.sim_Identity_Tag : Area TreeColors.Identity.Tag 20000 :=
  Area.closure Paint_Identity_Tag.correct Paint_Identity_Tag.covered Paint_Identity_Tag.check

theorem Built.sim_Identity_Tag_work : Built TreeColors.Identity.Tag.work 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 0 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Identity_Tag_ready : Built TreeColors.Identity.Tag.ready 10000000 := by
  apply Built.grow
  · exact (Trace.digit 1 _).pair (Trace.zero _)
  decide

theorem Built.sim_Identity_Tag_sweep : Built TreeColors.Identity.Tag.sweep 10000000 := by
  apply Built.grow
  · exact (Trace.digit 2 _).pair (Trace.zero _)
  decide

theorem Built.sim_Identity_Tag_halt : Built TreeColors.Identity.Tag.halt 10000000 := by
  apply Built.grow
  · exact (Trace.digit 3 _).pair (Trace.zero _)
  decide

theorem Built.sim_Identity_put : Built (@TreeColors.Identity.put) (10000000000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h5 := (Area.nat.localize h2.plus).list
    let h9 := (Area.nat.localize h5.plus).list
    let h11 := (Area.sim_Identity_Tag.localize h5.plus).prod (h9.prod h9)
    let h12 := h11.here
    let h13 := Area.sim_Identity_Tag.localize h11.plus
    let h14 := Area.nat.localize h11.plus
    let h15 := h14.list
    let h16 := h15.prod h15
    let h22 := Live.append h14
    let h25 := (Live.snd h13 h16).call h12
    let h30 := (h22.call ((Live.fst h15 h15).call h25)).call (((h2.here).down h5).down h11)
    let h36 := (h22.call ((Live.snd h15 h15).call h25)).call ((h5.here).down h11)
    let h37 := ((Live.paired h15 h15).call h30).call h36
    exact Live.close (h2.lam (h5.lam (h11.lam (((Live.paired h13 h16).call ((Live.fst h13 h16).call h12)).call h37))))
  decide

theorem Built.sim_Identity_degree : Built (@TreeColors.Identity.degree) (100000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h5 := (Area.sim_Identity_Tag.localize (fun _ : Unit => digit 0)).prod (h3.prod h3)
    let h7 := Built.add.localize h5.plus
    let h8 := Area.nat.localize h5.plus
    let h9 := Live.length h8
    let h10 := h8.list
    let h15 := (Live.snd (Area.sim_Identity_Tag.localize h5.plus) (h10.prod h10)).call (h5.here)
    let h24 := h9.call ((Live.snd h10 h10).call h15)
    let h25 := (h7.call ((h7.call (h9.call ((Live.fst h10 h10).call h15))).call (Live.nat 1 h5.plus))).call h24
    exact Live.close (h5.lam h25)
  decide

theorem Built.sim_Identity_Apply : Built (@TreeColors.Identity.Apply) (1000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h5 := (Area.sim_Identity_Tag.localize (fun _ : Unit => digit 0)).prod (h3.prod h3)
    let h7 := (h5.prod h5).list
    let h11 := (Area.nat.localize h7.plus).list
    let h13 := (Area.sim_Identity_Tag.localize h7.plus).prod (h11.prod h11)
    let h17 := (Area.nat.localize h13.plus).list
    let h19 := (Area.sim_Identity_Tag.localize h13.plus).prod (h17.prod h17)
    let h23 := (Area.nat.localize h19.plus).list
    let h25 := (Area.sim_Identity_Tag.localize h19.plus).prod (h23.prod h23)
    let h26 := h25.prod h25
    let h27 := h26.here
    let h30 := (Area.nat.localize h26.plus).list
    let h32 := (Area.sim_Identity_Tag.localize h26.plus).prod (h30.prod h30)
    let h42 := (Area.nat.localize h30.plus).list
    let h47 := ((Built.sim_Identity_put.localize h42.plus).call ((h30.here).down h42)).call (h42.here)
    let h50 := (Area.nat.localize h42.plus).list
    let h52 := (Area.sim_Identity_Tag.localize h42.plus).prod (h50.prod h50)
    let h55 := (h27.down h30).down h42
    let h62 := (h47.call ((Live.fst h52 h52).call h55)).is (((((h13.here).down h19).down h26).down h30).down h42)
    let h70 := h62.and ((h47.call ((Live.snd h52 h52).call h55)).is ((((h19.here).down h26).down h30).down h42))
    let h72 := h30.any (h42.any h70)
    let h73 := (((Live.mem (h32.prod h32)).call ((((h7.here).down h13).down h19).down h26)).call h27).and h72
    exact Live.close (h7.lam (h13.lam (h19.lam (h26.any h73))))
  decide

theorem Built.sim_Identity_diff : Built (@TreeColors.Identity.diff) (10000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h5 := (Area.sim_Identity_Tag.localize (fun _ : Unit => digit 0)).prod (h3.prod h3)
    let h9 := (Area.nat.localize h5.plus).list
    let h11 := (Area.sim_Identity_Tag.localize h5.plus).prod (h9.prod h9)
    let h15 := (Area.nat.localize h11.plus).list
    let h19 := ((Area.sim_Identity_Tag.localize h11.plus).prod (h15.prod h15)).arr (Area.int.localize h11.plus)
    let h20 := h19.here
    let h27 := h20.call ((h11.here).down h19)
    let h29 := h19.lam (((Built.int_sub.localize h19.plus).call (h20.call (((h5.here).down h11).down h19))).call h27)
    exact Live.close (h5.lam (h11.lam h29))
  decide

theorem Built.sim_Identity_Makes : Built (@TreeColors.Identity.Makes) (1000000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h5 := (Area.sim_Identity_Tag.localize (fun _ : Unit => digit 0)).prod (h3.prod h3)
    let h7 := (h5.prod h5).list
    let h9 := Area.nat.localize h7.plus
    let h13 := (Area.nat.localize h9.plus).list
    let h16 := Area.int.localize h9.plus
    let h18 := (((Area.sim_Identity_Tag.localize h9.plus).prod (h13.prod h13)).arr h16).arr h16
    let h22 := (Area.nat.localize h18.plus).list
    let h25 := Area.int.localize h18.plus
    let h28 := Area.prop.localize h18.plus
    let h29 := ((((Area.sim_Identity_Tag.localize h18.plus).prod (h22.prod h22)).arr h25).arr h25).arr h28
    let h30 := h29.here
    let h33 := (Area.nat.localize h29.plus).list
    let h35 := (Area.sim_Identity_Tag.localize h29.plus).prod (h33.prod h33)
    let h36 := Area.int.localize h29.plus
    let h37 := h35.arr h36
    let h38 := h37.here
    let h47 := (Area.nat.localize h35.plus).list
    let h49 := (Area.sim_Identity_Tag.localize h35.plus).prod (h47.prod h47)
    let h50 := h49.here
    let h56 := (((((h7.here).down h9).down h18).down h29).down h35).down h49
    let h58 := (h35.here).down h49
    let h61 := Built.upto.localize h49.plus
    let h62 := Built.sim_Identity_degree.localize h49.plus
    let h68 := ((((h9.here).down h18).down h29).down h35).down h49
    let h78 := ((h30.down h35).down h49).call (((Built.sim_Identity_diff.localize h49.plus).call h58).call h50)
    let h80 := ((h61.call (h62.call h58)).call h68).imp (((h61.call (h62.call h50)).call h68).imp h78)
    let h82 := h49.every (((((Built.sim_Identity_Apply.localize h49.plus).call h56).call h58).call h50).imp h80)
    let h84 := h37.arr h36
    let h88 := (Area.nat.localize h84.plus).list
    let h91 := Area.int.localize h84.plus
    let h93 := (((Area.sim_Identity_Tag.localize h84.plus).prod (h88.prod h88)).arr h91).arr h91
    let h95 := Area.int.localize h93.plus
    let h99 := ((h30.down h84).down h93).down h95
    let h101 := ((h84.here).down h93).down h95
    let h103 := (h93.here).down h95
    let h107 := (Area.nat.localize h95.plus).list
    let h111 := ((Area.sim_Identity_Tag.localize h95.plus).prod (h107.prod h107)).arr (Area.int.localize h95.plus)
    let h112 := h111.here
    let h119 := ((Built.int_mul.localize h111.plus).call ((h95.here).down h111)).call ((h101.down h111).call h112)
    let h125 := h99.call (h111.lam (((Built.int_add.localize h111.plus).call h119).call ((h103.down h111).call h112)))
    let h132 := h30.call ((h18.here).down h29)
    let h133 := (h84.every (h93.every (h95.every ((h99.call h101).imp ((h99.call h103).imp h125))))).imp h132
    let h134 := (h35.every h82).imp h133
    let h135 := (h30.call (h37.lam ((Built.sim_Int_ofNat.localize h37.plus).call (Live.nat 0 h37.plus)))).imp h134
    refine Live.close (Live.congr (h7.lam (h9.lam (h18.lam (h29.every h135)))) ?_)
    intro _
    funext b0 b1 b2
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Identity.Makes b0 b1) (@TreeColors.Identity.Makes.zero b0 b1)
        (@TreeColors.Identity.Makes.atom b0 b1) (@TreeColors.Identity.Makes.lin b0 b1)
    intro m r h0 h1 h2
    induction m with
    | @zero => exact h0
    | @atom x0 x1 x2 x3 x4 => exact h1 x0 x1 x2 x3 x4
    | @lin x0 x1 x2 _x3 _x4 ih0 ih1 => exact h2 x0 x1 x2 ih0 ih1
  decide

theorem Built.sim_Identity_Small : Built (@TreeColors.Identity.Small) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Area.nat.localize h1.plus).list
    let h7 := (Area.sim_Identity_Tag.localize h1.plus).prod (h5.prod h5)
    let h8 := h7.here
    let h9 := Area.sim_Identity_Tag.localize h7.plus
    let h11 := Live.cons h9
    let h18 := Area.nat.localize h7.plus
    let h27 := (h1.here).down h7
    let h29 := (Built.add.localize h7.plus).call (((Built.mul.localize h7.plus).call (Live.nat 2 h7.plus)).call h27)
    let h32 := (Built.range.localize h7.plus).call (h29.call (Live.nat 1 h7.plus))
    let h33 := ((Live.map h18 h9).call (Built.sim_Identity_Tag_work.localize h7.plus)).call h32
    let h34 := (h11.call (Built.sim_Identity_Tag_halt.localize h7.plus)).call h33
    let h35 := (h11.call (Built.sim_Identity_Tag_sweep.localize h7.plus)).call h34
    let h38 := h18.list
    let h41 := (Live.fst h9 (h38.prod h38)).call h8
    let h42 := ((Live.mem h9).call ((h11.call (Built.sim_Identity_Tag_ready.localize h7.plus)).call h35)).call h41
    let h43 := h38.here
    let h44 := Area.nat.localize h38.plus
    let h45 := h44.list
    let h47 := Live.cons h45
    let h53 := (Live.snd (Area.sim_Identity_Tag.localize h38.plus) (h45.prod h45)).call (h8.down h38)
    let h60 := (h47.call ((Live.snd h45 h45).call h53)).call (Live.nil h45)
    let h69 := h27.down h38
    let h72 := ((Built.add.localize h38.plus).call h69).call (Live.nat 2 h38.plus)
    let h74 := h44.here
    let h87 := ((Built.mul.localize h44.plus).call (Live.nat 2 h44.plus)).call (h69.down h44)
    let h90 := ((Built.add.localize h44.plus).call h87).call (Live.nat 1 h44.plus)
    let h91 := ((Built.upto.localize h44.plus).call h74).call h90
    let h93 := h44.every ((((Live.mem (Area.nat.localize h44.plus)).call (h43.down h44)).call h74).imp h91)
    let h94 := (((Built.upto.localize h38.plus).call ((Live.length h44).call h43)).call h72).and h93
    let h95 := (((Live.mem h45).call ((h47.call ((Live.fst h45 h45).call h53)).call h60)).call h43).imp h94
    exact Live.close (h1.lam (h7.lam (h42.and (h38.every h95))))
  decide

theorem Built.sim_Identity_Fits : Built (@TreeColors.Identity.Fits) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Area.nat.localize h1.plus).list
    let h7 := (Area.sim_Identity_Tag.localize h1.plus).prod (h5.prod h5)
    let h9 := (h7.prod h7).list
    let h13 := (Area.nat.localize h9.plus).list
    let h15 := (Area.sim_Identity_Tag.localize h9.plus).prod (h13.prod h13)
    let h16 := h15.prod h15
    let h21 := (Area.nat.localize h16.plus).list
    let h23 := (Area.sim_Identity_Tag.localize h16.plus).prod (h21.prod h21)
    let h24 := h23.prod h23
    let h26 := (h9.here).down h16
    let h34 := ((h1.here).down h9).down h16
    let h35 := ((Built.mul.localize h16.plus).call (Live.nat 6 h16.plus)).call h34
    let h38 := ((Built.add.localize h16.plus).call h35).call (Live.nat 4 h16.plus)
    let h40 := h24.here
    let h43 := (Area.nat.localize h24.plus).list
    let h45 := (Area.sim_Identity_Tag.localize h24.plus).prod (h43.prod h43)
    let h46 := h45.prod h45
    let h54 := ((Live.mem h46).call (((Live.cons h46).call ((h16.here).down h24)).call (h26.down h24))).call h40
    let h57 := (Built.sim_Identity_Small.localize h24.plus).call (h34.down h24)
    let h65 := h54.imp ((h57.call ((Live.fst h45 h45).call h40)).and (h57.call ((Live.snd h45 h45).call h40)))
    let h67 := (((Built.upto.localize h16.plus).call ((Live.length h24).call h26)).call h38).and (h24.every h65)
    exact Live.close (h1.lam (h9.lam (h16.lam h67)))
  decide

theorem Built.sim_Identity_First : Built (@TreeColors.Identity.First) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Area.nat.localize h1.plus).list
    let h7 := (Area.sim_Identity_Tag.localize h1.plus).prod (h5.prod h5)
    let h9 := (h7.prod h7).list
    let h13 := (Area.nat.localize h9.plus).list
    let h15 := (Area.sim_Identity_Tag.localize h9.plus).prod (h13.prod h13)
    let h16 := h15.prod h15
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.here
    let h26 := ((h9.here).down h16).down h18
    let h27 := ((Built.sim_Identity_Fits.localize h18.plus).call ((((h1.here).down h9).down h16).down h18)).call h26
    let h28 := (h16.here).down h18
    let h35 := Area.nat.localize h18.plus
    let h36 := h35.list
    let h38 := (Area.sim_Identity_Tag.localize h18.plus).prod (h36.prod h36)
    let h43 := (Live.snd h38 h38).call h28
    let h44 := ((Built.sim_Identity_diff.localize h18.plus).call ((Live.fst h38 h38).call h28)).call h43
    let h46 := h35.here
    let h54 := (Area.nat.localize h35.plus).list
    let h56 := (Area.sim_Identity_Tag.localize h35.plus).prod (h54.prod h54)
    let h58 := h28.down h35
    let h62 := (Live.snd h56 h56).call h58
    let h63 := ((Built.sim_Identity_diff.localize h35.plus).call ((Live.fst h56 h56).call h58)).call h62
    let h68 := ((Built.upto.localize h35.plus).call (h19.down h35)).call h46
    let h69 := ((((Built.sim_Identity_Makes.localize h35.plus).call (h26.down h35)).call h46).call h63).imp h68
    let h71 := ((((Built.sim_Identity_Makes.localize h18.plus).call h26).call h19).call h44).and (h35.every h69)
    exact Live.close (h1.lam (h9.lam (h16.lam (h18.lam ((h27.call h28).and h71)))))
  decide

theorem Built.sim_Identity_width : Built (@TreeColors.Identity.width) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h8 := (Area.nat.localize h4.plus).list
    let h10 := (Area.sim_Identity_Tag.localize h4.plus).prod (h8.prod h8)
    let h12 := (h10.prod h10).list
    let h16 := (Area.nat.localize h12.plus).list
    let h18 := (Area.sim_Identity_Tag.localize h12.plus).prod (h16.prod h16)
    let h19 := h18.prod h18
    let h26 := (h12.here).down h19
    let h27 := ((Built.sim_Identity_First.localize h19.plus).call ((((h1.here).down h4).down h12).down h19)).call h26
    let h34 := h4.lam (h12.any (h19.any ((h27.call (h19.here)).call (((h4.here).down h12).down h19))))
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call h34))
  decide

theorem Built.sim_fortyThirdEntry : Built (@TreeColors.fortyThirdEntry) (10000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fortySecondEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Identity_width.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory43 : 2^TreeColors.fortyThirdEntry < capacitor :=
  affordable Built.sim_fortyThirdEntry (q:=232) (by decide) (by decide)

end
end Kinetic
