import KineticArchives

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Levels_growth87 : Built (@TreeColors.Levels.growth87) (100000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source87.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_mobilize.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_OwnCode_decode : Built (@TreeColors.OwnCode.decode) (100000000000000000) := by
  apply Built.grow
  · let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr (Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0))
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h7 := Area.sim_Desk_Cmd.localize h5.plus
    let h8 := h7.here
    let h11 := h6.down h7
    let h12 := ((Built.sim_Exchange_code.localize h7.plus).call h8).is h11
    let h13 := (h3.here).down h5
    let h24 := ((h7.any h12).neg).imp ((h13.call h6).is (Built.sim_Desk_Cmd_reset.localize h5.plus))
    refine Live.close (Live.solve (h3.lam (h5.every ((h7.every (h12.imp (((h13.down h7).call h11).is h8))).and h24))) ?_)
    intro _ g
    dsimp only
    constructor
    · intro h
      funext i
      by_cases w : ∃ p, TreeColors.Exchange.code p = i
      · obtain ⟨p,rfl⟩ := w
        exact (TreeColors.OwnCode.back p).trans ((h _).1 p rfl).symm
      rw [TreeColors.OwnCode.decode,dite_eq_right w]
      exact ((h _).2 w).symm
    rintro rfl i
    refine ⟨fun p e => ?_,fun w => ?_⟩
    · subst i;exact TreeColors.OwnCode.back p
    rw [TreeColors.OwnCode.decode,dite_eq_right w]
  decide

theorem Built.sim_OwnCode_bit : Built (@TreeColors.OwnCode.bit) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h10 := (Built.sim_OwnCode_decode.localize h4.plus).call h5
    let h13 := Live.nat 0 h4.plus
    let h14 := ((((Built.sim_Desk_Solves.localize h4.plus).call ((h2.here).down h4)).call h10).call h5).call h13
    exact Live.close (h2.lam (h4.lam (h14.ite (Live.nat 1 h4.plus) h13)))
  decide

theorem Built.sim_OwnCode_newRow : Built (@TreeColors.OwnCode.newRow) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h5 := h4.here
    let h8 := Live.nat 2 h4.plus
    let h12 := (h2.here).down h4
    let h15 := ((Built.div.localize h4.plus).call h5).call h8
    let h19 := ((Built.sim_OwnCode_bit.localize h4.plus).call h12).call h15
    let h20 := ((((Built.mod.localize h4.plus).call h5).call h8).is (Live.nat 0 h4.plus)).ite (h12.call h15) h19
    exact Live.close (h2.lam (h4.lam h20))
  decide

theorem Built.sim_OwnCode_stages : Built (@TreeColors.OwnCode.stages) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h11 := ((Live.sim_repeatOp (h6.arr h6)).call (Built.sim_OwnCode_newRow.localize h4.plus)).call (h4.here)
    exact Live.close (h2.lam (h4.lam (h11.call ((h2.here).down h4))))
  decide

theorem Built.sim_OwnCode_slot : Built (@TreeColors.OwnCode.slot) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h7 := (h3.here).down h5
    let h14 := ((Built.mul.localize h5.plus).call h6).call (Live.nat 2 h5.plus)
    let h17 := Area.nat.localize h5.plus
    let h18 := h17.here
    let h19 := h7.down h17
    let h22 := h6.down h17
    let h30 := ((Built.mul.localize h17.plus).call ((h19.call h18).call h22)).call (Live.nat 2 h17.plus)
    let h33 := ((Built.add.localize h17.plus).call h30).call (Live.nat 1 h17.plus)
    let h36 := h5.every (h17.every (((h19.call (h18.succ)).call h22).is h33))
    refine Live.close (Live.solve (h3.lam ((h5.every (((h7.call (Live.nat 0 h5.plus)).call h6).is h14)).and h36)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext m a1
      induction m generalizing a1 with
      | zero => rw [TreeColors.OwnCode.slot.eq_1,t0];rfl
      | succ m ih => rw [TreeColors.OwnCode.slot.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.OwnCode.slot.eq_1,@TreeColors.OwnCode.slot.eq_2⟩
  decide

theorem Built.sim_OwnCode_weave : Built (@TreeColors.OwnCode.weave) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := (h1.arr h2).arr h2
    let h6 := Area.nat.localize h4.plus
    let h8 := h6.arr (h6.arr h6)
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h12 := Area.nat.localize h10.plus
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.here
    let h17 := (h12.here).down h14
    let h21 := (h11.down h12).down h14
    let h22 := (((Built.sim_OwnCode_slot.localize h14.plus).call h17).call h15).is h21
    let h24 := ((h4.here).down h8).down h10
    let h27 := (h8.here).down h10
    let h29 := (h27.down h12).down h14
    let h36 := h14.every (h22.imp (((((h24.down h12).down h14).call h29).call h21).is ((h29.call h17).call h15)))
    let h45 := (h12.every (h14.every (h22.neg))).imp (((h24.call h27).call h11).is (Live.nat 0 h10.plus))
    refine Live.close (Live.solve (h4.lam (h8.every (h10.every ((h12.every h36).and h45)))) ?_)
    intro _ g
    dsimp only
    constructor
    · intro h
      funext f i
      by_cases w : ∃ t : Nat × Nat, TreeColors.OwnCode.slot t.1 t.2 = i
      · obtain ⟨⟨k,x⟩,rfl⟩ := w
        exact (TreeColors.OwnCode.readWeave f k x).trans ((h f _).1 k x rfl).symm
      rw [TreeColors.OwnCode.weave,dite_eq_right w]
      exact ((h f i).2 (fun k x e => w ⟨(k,x),e⟩)).symm
    rintro rfl f i
    refine ⟨fun k x e => ?_,fun w => ?_⟩
    · subst i;exact TreeColors.OwnCode.readWeave f k x
    rw [TreeColors.OwnCode.weave,dite_eq_right]
    rintro ⟨⟨k,x⟩,e⟩
    exact w k x e
  decide

theorem Built.sim_OwnCode_all : Built (@TreeColors.OwnCode.all) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := (Built.sim_OwnCode_stages.localize h2.plus).call (h2.here)
    exact Live.close (h2.lam ((Built.sim_OwnCode_weave.localize h2.plus).call h6))
  decide

theorem Built.sim_Levels_source88 : Built (@TreeColors.Levels.source88) (10000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h3 := h2.arr h2
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.arr h5
    let h12 := ((Built.sim_Levels_source87.localize h6.plus).call ((h3.here).down h6)).call (h6.here)
    exact Live.close (h3.lam (h6.lam ((Built.sim_OwnCode_all.localize h6.plus).call h12)))
  decide

theorem Built.sim_Levels_growth88 : Built (@TreeColors.Levels.growth88) (100000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_source88.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Levels_growth87.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_boost.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_Levels_engine88 : Built (@TreeColors.Levels.engine88) (1000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_engine87.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_growth88.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Levels_control88 : Built (@TreeColors.Levels.control88) (10000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Levels_control87.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Levels_engine88.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_OwnCode_Time : Built (@TreeColors.OwnCode.Time) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.sim_Desk_Cmd.localize h2.plus
    let h7 := (Area.nat.localize h4.plus).list
    let h10 := (Area.nat.localize h7.plus).list
    let h12 := Area.nat.localize h10.plus
    let h15 := Area.nat.localize h12.plus
    let h16 := h15.list
    let h21 := (Area.sim_Desk_Cmd.localize h12.plus).arr (h16.arr (h16.arr (h15.arr (Area.prop.localize h12.plus))))
    let h22 := h21.here
    let h23 := Area.nat.localize h21.plus
    let h24 := h23.list
    let h30 := Area.nat.localize h24.plus
    let h35 := ((Live.cons h30).call (Live.nat 0 h24.plus)).call (Live.nil h30)
    let h36 := (((h22.down h24).call (Built.sim_Desk_Cmd_reset.localize h24.plus)).call (h24.here)).call h35
    let h40 := h23.here
    let h41 := Area.nat.localize h23.plus
    let h42 := h41.list
    let h43 := h42.here
    let h44 := h22.down h23
    let h45 := h44.down h42
    let h49 := Live.cons (Area.nat.localize h42.plus)
    let h50 := h40.down h42
    let h51 := h49.call h50
    let h52 := h51.call h43
    let h61 := ((((((((h2.here).down h4).down h7).down h10).down h12).down h21).down h23).down h42).call h50
    let h64 := ((h45.call (Built.sim_Desk_Cmd_ask.localize h42.plus)).call h52).call ((h49.call h61).call h43)
    let h65 := Live.nat 1 h42.plus
    let h76 := (h49.call (((Built.add.localize h42.plus).call h50).call h65)).call h43
    let h79 := h42.every ((((h45.call (Built.sim_Desk_Cmd_inc.localize h42.plus)).call h52).call h76).call h65)
    let h88 := (h49.call (((Built.sub.localize h42.plus).call h50).call h65)).call h43
    let h91 := h42.every ((((h45.call (Built.sim_Desk_Cmd_dec.localize h42.plus)).call h52).call h88).call h65)
    let h98 := (((h45.call (Built.sim_Desk_Cmd_dup.localize h42.plus)).call h52).call (h51.call h52)).call h65
    let h106 := h42.every ((((h45.call (Built.sim_Desk_Cmd_del.localize h42.plus)).call h52).call h43).call h65)
    let h110 := (Area.nat.localize h41.plus).list
    let h111 := h110.here
    let h113 := (h44.down h41).down h110
    let h117 := Live.cons (Area.nat.localize h110.plus)
    let h119 := (h40.down h41).down h110
    let h120 := h117.call h119
    let h121 := (h41.here).down h110
    let h122 := h117.call h121
    let h124 := h120.call (h122.call h111)
    let h128 := ((h113.call (Built.sim_Desk_Cmd_swap.localize h110.plus)).call h124).call (h122.call (h120.call h111))
    let h129 := Live.nat 1 h110.plus
    let h141 := (h117.call (((Built.sub.localize h110.plus).call h121).call h119)).call h111
    let h144 := h110.every ((((h113.call (Built.sim_Desk_Cmd_sub.localize h110.plus)).call h124).call h141).call h129)
    let h147 := Area.sim_Desk_Cmd.localize h21.plus
    let h148 := h147.here
    let h149 := Area.sim_Desk_Cmd.localize h147.plus
    let h152 := (Area.nat.localize h149.plus).list
    let h155 := (Area.nat.localize h152.plus).list
    let h158 := (Area.nat.localize h155.plus).list
    let h160 := Area.nat.localize h158.plus
    let h162 := Area.nat.localize h160.plus
    let h163 := h162.here
    let h164 := h22.down h147
    let h170 := (((((h164.down h149).down h152).down h155).down h158).down h160).down h162
    let h176 := (((((h148.down h149).down h152).down h155).down h158).down h160).down h162
    let h181 := ((((h152.here).down h155).down h158).down h160).down h162
    let h185 := (((h155.here).down h158).down h160).down h162
    let h187 := (h160.here).down h162
    let h193 := (((((h149.here).down h152).down h155).down h158).down h160).down h162
    let h197 := ((h158.here).down h160).down h162
    let h205 := ((h170.call (((Built.sim_Desk_Cmd_seq.localize h162.plus).call h176).call h193)).call h181).call h197
    let h206 := Built.add.localize h162.plus
    let h212 := h205.call ((h206.call ((h206.call h187).call h163)).call (Live.nat 1 h162.plus))
    let h213 := ((((h170.call h193).call h185).call h197).call h163).imp h212
    let h217 := h158.every (h160.every (h162.every (((((h170.call h176).call h181).call h185).call h187).imp h213)))
    let h222 := Area.nat.localize h147.plus
    let h223 := h222.here
    let h224 := Area.nat.localize h222.plus
    let h227 := (Area.nat.localize h224.plus).list
    let h229 := Area.nat.localize h227.plus
    let h230 := h229.here
    let h231 := h164.down h222
    let h234 := ((h231.down h224).down h227).down h229
    let h235 := h148.down h222
    let h238 := ((h235.down h224).down h227).down h229
    let h240 := Area.nat.localize h229.plus
    let h241 := Live.cons h240
    let h245 := h241.call (((h223.down h224).down h227).down h229)
    let h246 := Live.nil h240
    let h251 := h241.call (((h224.here).down h227).down h229)
    let h258 := (h227.here).down h229
    let h261 := h251.call h258
    let h262 := ((h234.call ((Built.sim_Desk_Cmd_call.localize h229.plus).call h238)).call (h245.call h258)).call h261
    let h267 := h262.call (((Built.add.localize h229.plus).call h230).call (Live.nat 1 h229.plus))
    let h269 := h229.every (((((h234.call h238).call (h245.call h246)).call (h251.call h246)).call h230).imp h267)
    let h274 := h222.list
    let h285 := ((Live.cons (Area.nat.localize h274.plus)).call (Live.nat 0 h274.plus)).call (h274.here)
    let h286 := ((h164.down h274).call ((Built.sim_Desk_Cmd_loop.localize h274.plus).call (h148.down h274))).call h285
    let h292 := h224.list
    let h295 := (Area.nat.localize h292.plus).list
    let h298 := (Area.nat.localize h295.plus).list
    let h300 := Area.nat.localize h298.plus
    let h302 := Area.nat.localize h300.plus
    let h303 := h302.here
    let h308 := ((((h231.down h292).down h295).down h298).down h300).down h302
    let h313 := ((((h235.down h292).down h295).down h298).down h300).down h302
    let h317 := Built.add.localize h302.plus
    let h324 := Live.nat 1 h302.plus
    let h325 := (h317.call (((((h223.down h292).down h295).down h298).down h300).down h302)).call h324
    let h330 := ((((h292.here).down h295).down h298).down h300).down h302
    let h331 := ((Live.cons (Area.nat.localize h302.plus)).call h325).call h330
    let h335 := (((h295.here).down h298).down h300).down h302
    let h337 := (h300.here).down h302
    let h341 := h308.call ((Built.sim_Desk_Cmd_loop.localize h302.plus).call h313)
    let h344 := ((h298.here).down h300).down h302
    let h353 := ((h341.call h331).call h344).call ((h317.call ((h317.call h337).call h303)).call h324)
    let h354 := (((h341.call h335).call h344).call h303).imp h353
    let h358 := h298.every (h300.every (h302.every (((((h308.call h313).call h331).call h335).call h337).imp h354)))
    let h370 := (((h7.here).down h10).down h12).down h21
    let h373 := ((h10.here).down h12).down h21
    let h375 := (h12.here).down h21
    let h376 := (((h22.call (((((h4.here).down h7).down h10).down h12).down h21)).call h370).call h373).call h375
    let h377 := (h147.every (h222.every (h292.every (h295.every h358)))).imp h376
    let h378 := (h147.every (h274.every ((h286.call h285).call (Live.nat 1 h274.plus)))).imp h377
    let h379 := (h147.every (h222.every (h224.every (h227.every h269)))).imp h378
    let h381 := (h23.every (h41.every h144)).imp ((h147.every (h149.every (h152.every (h155.every h217)))).imp h379)
    let h383 := (h23.every h106).imp ((h23.every (h41.every (h110.every (h128.call h129)))).imp h381)
    let h386 := (h23.every h79).imp ((h23.every h91).imp ((h23.every (h42.every h98)).imp h383))
    let h388 := (h24.every (h36.call (Live.nat 1 h24.plus))).imp ((h23.every (h42.every (h64.call h65))).imp h386)
    refine Live.close (Live.congr (h2.lam (h4.lam (h7.lam (h10.lam (h12.lam (h21.every h388)))))) ?_)
    intro _
    funext b0 b1 b2 b3 b4
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.OwnCode.Time b0) (@TreeColors.OwnCode.Time.reset b0) (@TreeColors.OwnCode.Time.ask
        b0) (@TreeColors.OwnCode.Time.inc b0) (@TreeColors.OwnCode.Time.dec b0) (@TreeColors.OwnCode.Time.dup b0)
        (@TreeColors.OwnCode.Time.del b0) (@TreeColors.OwnCode.Time.swap b0) (@TreeColors.OwnCode.Time.sub b0)
        (@TreeColors.OwnCode.Time.seq b0) (@TreeColors.OwnCode.Time.call b0) (@TreeColors.OwnCode.Time.done b0)
        (@TreeColors.OwnCode.Time.more b0)
    intro m r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    induction m with
    | @reset x0 => exact h0 x0
    | @ask x0 x1 => exact h1 x0 x1
    | @inc x0 x1 => exact h2 x0 x1
    | @dec x0 x1 => exact h3 x0 x1
    | @dup x0 x1 => exact h4 x0 x1
    | @del x0 x1 => exact h5 x0 x1
    | @swap x0 x1 x2 => exact h6 x0 x1 x2
    | @sub x0 x1 x2 => exact h7 x0 x1 x2
    | @seq x0 x1 x2 x3 x4 x5 x6 _x7 _x8 ih0 ih1 => exact h8 x0 x1 x2 x3 x4 x5 x6 ih0 ih1
    | @call x0 x1 x2 x3 x4 _x5 ih0 => exact h9 x0 x1 x2 x3 x4 ih0
    | @done x0 x1 => exact h10 x0 x1
    | @more x0 x1 x2 x3 x4 x5 x6 _x7 _x8 ih0 ih1 => exact h11 x0 x1 x2 x3 x4 x5 x6 ih0 ih1
  decide

theorem Built.sim_OwnCode_seen : Built (@TreeColors.OwnCode.seen) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h21 := (h6.here).down h8
    let h22 := (Built.sim_OwnCode_decode.localize h8.plus).call h21
    let h23 := ((Built.sim_OwnCode_Time.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h22
    let h24 := Area.nat.localize h8.plus
    let h25 := Live.cons h24
    let h27 := Live.nil h24
    let h34 := ((h23.call ((h25.call h21).call h27)).call ((h25.call (Live.nat 0 h8.plus)).call h27)).call h9
    let h37 := h6.lam (h8.any ((((Built.upto.localize h8.plus).call h9).call (((h4.here).down h6).down h8)).and h34))
    exact Live.close (h2.lam (h4.lam h37))
  decide

theorem Built.sim_OwnCode_guess : Built (@TreeColors.OwnCode.guess) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h13 := ((Built.sim_OwnCode_seen.localize h6.plus).call (((h2.here).down h4).down h6)).call ((h4.here).down h6)
    exact Live.close (h2.lam (h4.lam (h6.lam ((h13.call (h6.here)).ite (Live.nat 1 h6.plus) (Live.nat 0 h6.plus)))))
  decide

theorem Built.sim_OwnCode_stable : Built (@TreeColors.OwnCode.stable) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Desk_Cmd.localize h6.plus
    let h9 := h8.here
    let h19 := ((Built.mul.localize h8.plus).call (Live.nat 2 h8.plus)).call (((h4.here).down h6).down h8)
    let h20 := ((Built.upto.localize h8.plus).call ((Built.sim_Desk_depth.localize h8.plus).call h9)).call h19
    let h21 := Area.nat.localize h8.plus
    let h22 := h21.here
    let h32 := ((((h2.here).down h4).down h6).down h8).down h21
    let h37 := (Built.sim_Exchange_code.localize h21.plus).call (h9.down h21)
    let h41 := ((Built.sim_OwnCode_bit.localize h21.plus).call h32).call h37
    let h42 := ((((Built.sim_OwnCode_guess.localize h21.plus).call h32).call h22).call h37).is h41
    let h44 := h21.every ((((Built.upto.localize h21.plus).call (((h6.here).down h8).down h21)).call h22).imp h42)
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.every (h20.imp h44)))))
  decide

theorem Built.sim_OwnCode_settle : Built (@TreeColors.OwnCode.settle) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_OwnCode_stable.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_OwnCode_run : Built (@TreeColors.OwnCode.run) (1000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_OwnCode_settle.localize (fun _ : Unit => digit 0)
    let h4 := Built.sim_Drops_run.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Levels_control88.localize (fun _ : Unit => digit 0)).call h2).call h4)
  decide

theorem Built.sim_eightyEighthEntry : Built (@TreeColors.eightyEighthEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_eightySeventhEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_OwnCode_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 824 in
theorem victory88 : 2^TreeColors.eightyEighthEntry < capacitor :=
  affordable Built.sim_eightyEighthEntry (q:=412) (by decide) (by decide)

end
end Kinetic
