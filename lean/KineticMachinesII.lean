import KineticEcho

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Desk_Cmd

def encode : TreeColors.Desk.Cmd → Signal
  | .reset => pair (digit 0) (digit 0)
  | .ask => pair (digit 1) (digit 0)
  | .inc => pair (digit 2) (digit 0)
  | .dec => pair (digit 3) (digit 0)
  | .dup => pair (digit 4) (digit 0)
  | .del => pair (digit 5) (digit 0)
  | .swap => pair (digit 6) (digit 0)
  | .sub => pair (digit 7) (digit 0)
  | .seq x0 x1 => pair (digit 8) (pair (encode x0) (pair (encode x1) (digit 0)))
  | .call x0 => pair (digit 9) (pair (encode x0) (digit 0))
  | .loop x0 => pair (digit 10) (pair (encode x0) (digit 0))

theorem unstamp {lft rgt : TreeColors.Desk.Cmd} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | reset =>
    cases rgt with
    | reset =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | ask =>
    cases rgt with
    | ask =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | inc =>
    cases rgt with
    | inc =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | dec =>
    cases rgt with
    | dec =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | dup =>
    cases rgt with
    | dup =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | del =>
    cases rgt with
    | del =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | swap =>
    cases rgt with
    | swap =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | sub =>
    cases rgt with
    | sub =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | seq x0 x1 ih0 ih1 =>
    cases rgt with
    | seq x0b x1b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := ih1 (pairEq.mp q).1
      rw [h0, h1]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | call x0 ih0 =>
    cases rgt with
    | call x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | loop x0 ih0 =>
    cases rgt with
    | loop x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Desk.Cmd := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (has w (pair (digit 1) (digit 0))) ∧
  (has w (pair (digit 2) (digit 0))) ∧
  (has w (pair (digit 3) (digit 0))) ∧
  (has w (pair (digit 4) (digit 0))) ∧
  (has w (pair (digit 5) (digit 0))) ∧
  (has w (pair (digit 6) (digit 0))) ∧
  (has w (pair (digit 7) (digit 0))) ∧
  (∀ x0 x1, has w x0 → has w x1 → has w (pair (digit 8) (pair x0 (pair x1 (digit 0))))) ∧
  (∀ x0, has w x0 → has w (pair (digit 9) (pair x0 (digit 0)))) ∧
  (∀ x0, has w x0 → has w (pair (digit 10) (pair x0 (digit 0))))

theorem correct : stable (field TreeColors.Desk.Cmd) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact sent TreeColors.Desk.Cmd.reset
  · exact sent TreeColors.Desk.Cmd.ask
  · exact sent TreeColors.Desk.Cmd.inc
  · exact sent TreeColors.Desk.Cmd.dec
  · exact sent TreeColors.Desk.Cmd.dup
  · exact sent TreeColors.Desk.Cmd.del
  · exact sent TreeColors.Desk.Cmd.swap
  · exact sent TreeColors.Desk.Cmd.sub
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Desk.Cmd) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Desk.Cmd) h1
    exact sent (TreeColors.Desk.Cmd.seq x0b x1b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Desk.Cmd) h0
    exact sent (TreeColors.Desk.Cmd.call x0b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Desk.Cmd) h0
    exact sent (TreeColors.Desk.Cmd.loop x0b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Desk.Cmd, has w (send val) := by
  rintro w ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ val
  induction val with
  | reset => exact p0
  | ask => exact p1
  | inc => exact p2
  | dec => exact p3
  | dup => exact p4
  | del => exact p5
  | swap => exact p6
  | sub => exact p7
  | seq x0 x1 ih0 ih1 => exact p8 _ _ ih0 ih1
  | call x0 ih0 => exact p9 _ ih0
  | loop x0 ih0 => exact p10 _ ih0

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h2 := Trace.zero (fun s : Signal => s)
    let h19 := h1.relay
    let h20 := Trace.input (fun s : Signal => s)
    let h21 := h19.relay
    let h22 := h20.relay
    let h23 := Trace.input (extend (fun s : Signal => s))
    let h26 := h22.pair (h23.pair (Trace.zero (extend (extend (fun s : Signal => s)))))
    let h30 := (h21.inside h23).ifThen (h21.inside ((Trace.digit 8 (extend (extend (fun s : Signal => s)))).pair h26))
    let h36 := h20.pair (Trace.zero (extend (fun s : Signal => s)))
    let h39 := h19.inside h20
    let h41 := (h39.ifThen (h19.inside ((Trace.digit 9 (extend (fun s : Signal => s))).pair h36))).forallWire
    let h45 := (h39.ifThen (h19.inside ((Trace.digit 10 (extend (fun s : Signal => s))).pair h36))).forallWire
    let h47 := ((((h21.inside h22).ifThen h30).forallWire).forallWire).both (h41.both h45)
    let h48 := (h1.inside ((Trace.digit 7 (fun s : Signal => s)).pair h2)).both h47
    let h49 := (h1.inside ((Trace.digit 6 (fun s : Signal => s)).pair h2)).both h48
    let h50 := (h1.inside ((Trace.digit 5 (fun s : Signal => s)).pair h2)).both h49
    let h51 := (h1.inside ((Trace.digit 4 (fun s : Signal => s)).pair h2)).both h50
    let h52 := (h1.inside ((Trace.digit 3 (fun s : Signal => s)).pair h2)).both h51
    let h53 := (h1.inside ((Trace.digit 2 (fun s : Signal => s)).pair h2)).both h52
    let h54 := (h1.inside ((Trace.digit 1 (fun s : Signal => s)).pair h2)).both h53
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair h2)).both h54)
  decide

end Paint_Desk_Cmd

theorem Area.sim_Desk_Cmd : Area TreeColors.Desk.Cmd 20000 :=
  Area.closure Paint_Desk_Cmd.correct Paint_Desk_Cmd.covered Paint_Desk_Cmd.check

theorem Built.sim_Desk_Cmd_reset : Built TreeColors.Desk.Cmd.reset 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_ask : Built TreeColors.Desk.Cmd.ask 10000000 := by
  apply Built.grow
  · exact (Trace.digit 1 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_inc : Built TreeColors.Desk.Cmd.inc 10000000 := by
  apply Built.grow
  · exact (Trace.digit 2 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_dec : Built TreeColors.Desk.Cmd.dec 10000000 := by
  apply Built.grow
  · exact (Trace.digit 3 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_dup : Built TreeColors.Desk.Cmd.dup 10000000 := by
  apply Built.grow
  · exact (Trace.digit 4 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_del : Built TreeColors.Desk.Cmd.del 10000000 := by
  apply Built.grow
  · exact (Trace.digit 5 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_swap : Built TreeColors.Desk.Cmd.swap 10000000 := by
  apply Built.grow
  · exact (Trace.digit 6 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_sub : Built TreeColors.Desk.Cmd.sub 10000000 := by
  apply Built.grow
  · exact (Trace.digit 7 _).pair (Trace.zero _)
  decide

theorem Built.sim_Desk_Cmd_seq : Built TreeColors.Desk.Cmd.seq 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Desk_Cmd
    apply Routed.abs Area.sim_Desk_Cmd
    exact (Trace.digit 8 _).pair (((Routed.var _ TreeColors.Desk.Cmd).wk TreeColors.Desk.Cmd).trace.pair ((Routed.var _ TreeColors.Desk.Cmd).trace.pair (Trace.zero _)))
  decide

theorem Built.sim_Desk_Cmd_call : Built TreeColors.Desk.Cmd.call 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Desk_Cmd
    exact (Trace.digit 9 _).pair ((Routed.var _ TreeColors.Desk.Cmd).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Desk_Cmd_loop : Built TreeColors.Desk.Cmd.loop 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Desk_Cmd
    exact (Trace.digit 10 _).pair ((Routed.var _ TreeColors.Desk.Cmd).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Desk_depth : Built (@TreeColors.Desk.depth) (1000000000) := by
  apply Built.grow
  · let h3 := (Area.sim_Desk_Cmd.localize (fun _ : Unit => digit 0)).arr (Area.nat.localize (fun _ : Unit => digit 0))
    let h5 := Area.sim_Desk_Cmd.localize h3.plus
    let h6 := h5.here
    let h7 := Area.sim_Desk_Cmd.localize h5.plus
    let h8 := h7.here
    let h9 := (h3.here).down h5
    let h10 := h9.down h7
    let h12 := h6.down h7
    let h21 := ((Built.max.localize h7.plus).call (h10.call h12)).call (h10.call h8)
    let h24 := ((Built.add.localize h7.plus).call h21).call (Live.nat 1 h7.plus)
    let h27 := h5.every (h7.every ((h10.call (((Built.sim_Desk_Cmd_seq.localize h7.plus).call h12).call h8)).is h24))
    let h32 := h9.call h6
    let h34 := Live.nat 1 h5.plus
    let h35 := ((Built.add.localize h5.plus).call h32).call h34
    let h43 := Area.sim_Desk_Cmd.localize h7.plus
    let h50 := (h12.down h43).is (((Built.sim_Desk_Cmd_seq.localize h43.plus).call (h8.down h43)).call (h43.here))
    let h58 := Live.no h7.plus
    let h67 := (h7.every ((h12.is ((Built.sim_Desk_Cmd_loop.localize h7.plus).call h8)).imp h58)).imp (h32.is h34)
    let h68 := (h7.every ((h12.is ((Built.sim_Desk_Cmd_call.localize h7.plus).call h8)).imp h58)).imp h67
    let h70 := h5.every ((h7.every (h43.every (h50.imp (Live.no h43.plus)))).imp h68)
    let h71 := (h5.every ((h9.call ((Built.sim_Desk_Cmd_loop.localize h5.plus).call h6)).is h35)).and h70
    let h73 := h27.and ((h5.every ((h9.call ((Built.sim_Desk_Cmd_call.localize h5.plus).call h6)).is h35)).and h71)
    refine Live.close (Live.solve (h3.lam h73) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨s,a,b,q⟩
      funext t
      induction t with
      | seq x y h k => rw [TreeColors.Desk.depth,s,h,k]
      | call x h => rw [TreeColors.Desk.depth,a,h]
      | loop x h => rw [TreeColors.Desk.depth,b,h]
      | reset | ask | inc | dec | dup | del | swap | sub => symm;apply q <;> intros <;> contradiction
    rintro rfl
    exact ⟨@TreeColors.Desk.depth.eq_1,@TreeColors.Desk.depth.eq_2,
      @TreeColors.Desk.depth.eq_3,@TreeColors.Desk.depth.eq_4⟩
  decide

theorem Built.sim_Desk_Run : Built (@TreeColors.Desk.Run) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h6 := (Area.nat.localize h2.plus).list
    let h7 := Area.prop.localize h2.plus
    let h10 := (Area.sim_Desk_Cmd.localize h2.plus).arr (h6.arr (h6.arr h7))
    let h11 := h10.arr h7
    let h13 := Area.sim_Desk_Cmd.localize h11.plus
    let h16 := (Area.nat.localize h13.plus).list
    let h19 := (Area.nat.localize h16.plus).list
    let h23 := (Area.nat.localize h19.plus).list
    let h27 := (Area.sim_Desk_Cmd.localize h19.plus).arr (h23.arr (h23.arr (Area.prop.localize h19.plus)))
    let h28 := h27.here
    let h41 := (h19.here).down h27
    let h42 := ((h28.call ((((h13.here).down h16).down h19).down h27)).call (((h16.here).down h19).down h27)).call h41
    let h45 := h19.lam (h27.every (((((((h11.here).down h13).down h16).down h19).down h27).call h28).imp h42))
    let h49 := h10.here
    let h50 := Area.nat.localize h10.plus
    let h51 := h50.list
    let h57 := Area.nat.localize h51.plus
    let h62 := ((Live.cons h57).call (Live.nat 0 h51.plus)).call (Live.nil h57)
    let h63 := (((h49.down h51).call (Built.sim_Desk_Cmd_reset.localize h51.plus)).call (h51.here)).call h62
    let h65 := h50.here
    let h66 := Area.nat.localize h50.plus
    let h67 := h66.list
    let h68 := h67.here
    let h69 := h49.down h50
    let h70 := h69.down h67
    let h74 := Live.cons (Area.nat.localize h67.plus)
    let h75 := h65.down h67
    let h76 := h74.call h75
    let h77 := h76.call h68
    let h84 := (h74.call (((((h2.here).down h10).down h50).down h67).call h75)).call h68
    let h87 := h50.every (h67.every (((h70.call (Built.sim_Desk_Cmd_ask.localize h67.plus)).call h77).call h84))
    let h93 := Live.nat 1 h67.plus
    let h96 := (h74.call (((Built.add.localize h67.plus).call h75).call h93)).call h68
    let h99 := h50.every (h67.every (((h70.call (Built.sim_Desk_Cmd_inc.localize h67.plus)).call h77).call h96))
    let h107 := (h74.call (((Built.sub.localize h67.plus).call h75).call h93)).call h68
    let h110 := h50.every (h67.every (((h70.call (Built.sim_Desk_Cmd_dec.localize h67.plus)).call h77).call h107))
    let h116 := h67.every (((h70.call (Built.sim_Desk_Cmd_dup.localize h67.plus)).call h77).call (h76.call h77))
    let h123 := h50.every (h67.every (((h70.call (Built.sim_Desk_Cmd_del.localize h67.plus)).call h77).call h68))
    let h126 := (Area.nat.localize h66.plus).list
    let h127 := h126.here
    let h129 := (h69.down h66).down h126
    let h133 := Live.cons (Area.nat.localize h126.plus)
    let h135 := (h65.down h66).down h126
    let h136 := h133.call h135
    let h137 := (h66.here).down h126
    let h138 := h133.call h137
    let h140 := h136.call (h138.call h127)
    let h144 := ((h129.call (Built.sim_Desk_Cmd_swap.localize h126.plus)).call h140).call (h138.call (h136.call h127))
    let h155 := (h133.call (((Built.sub.localize h126.plus).call h137).call h135)).call h127
    let h158 := h66.every (h126.every (((h129.call (Built.sim_Desk_Cmd_sub.localize h126.plus)).call h140).call h155))
    let h160 := Area.sim_Desk_Cmd.localize h10.plus
    let h161 := h160.here
    let h162 := Area.sim_Desk_Cmd.localize h160.plus
    let h165 := (Area.nat.localize h162.plus).list
    let h168 := (Area.nat.localize h165.plus).list
    let h171 := (Area.nat.localize h168.plus).list
    let h172 := h171.here
    let h173 := h49.down h160
    let h177 := (((h173.down h162).down h165).down h168).down h171
    let h181 := (((h161.down h162).down h165).down h168).down h171
    let h184 := ((h165.here).down h168).down h171
    let h186 := (h168.here).down h171
    let h190 := (((h162.here).down h165).down h168).down h171
    let h199 := ((h177.call (((Built.sim_Desk_Cmd_seq.localize h171.plus).call h181).call h190)).call h184).call h172
    let h201 := (((h177.call h181).call h184).call h186).imp ((((h177.call h190).call h186).call h172).imp h199)
    let h207 := Area.nat.localize h160.plus
    let h208 := h207.here
    let h209 := Area.nat.localize h207.plus
    let h212 := (Area.nat.localize h209.plus).list
    let h213 := h212.here
    let h214 := h173.down h207
    let h216 := (h214.down h209).down h212
    let h217 := h161.down h207
    let h219 := (h217.down h209).down h212
    let h221 := Area.nat.localize h212.plus
    let h222 := Live.cons h221
    let h225 := h222.call ((h208.down h209).down h212)
    let h226 := Live.nil h221
    let h230 := h222.call ((h209.here).down h212)
    let h238 := h230.call h213
    let h239 := ((h216.call ((Built.sim_Desk_Cmd_call.localize h212.plus).call h219)).call (h225.call h213)).call h238
    let h242 := h209.every (h212.every ((((h216.call h219).call (h225.call h226)).call (h230.call h226)).imp h239))
    let h245 := h207.list
    let h256 := ((Live.cons (Area.nat.localize h245.plus)).call (Live.nat 0 h245.plus)).call (h245.here)
    let h257 := ((h173.down h245).call ((Built.sim_Desk_Cmd_loop.localize h245.plus).call (h161.down h245))).call h256
    let h261 := h209.list
    let h264 := (Area.nat.localize h261.plus).list
    let h267 := (Area.nat.localize h264.plus).list
    let h268 := h267.here
    let h271 := ((h214.down h261).down h264).down h267
    let h274 := ((h217.down h261).down h264).down h267
    let h283 := Live.nat 1 h267.plus
    let h284 := ((Built.add.localize h267.plus).call (((h208.down h261).down h264).down h267)).call h283
    let h288 := ((Live.cons (Area.nat.localize h267.plus)).call h284).call (((h261.here).down h264).down h267)
    let h290 := (h264.here).down h267
    let h294 := h271.call ((Built.sim_Desk_Cmd_loop.localize h267.plus).call h274)
    let h299 := ((h294.call h290).call h268).imp ((h294.call h288).call h268)
    let h304 := h207.every (h261.every (h264.every (h267.every ((((h271.call h274).call h288).call h290).imp h299))))
    let h307 := (h160.every (h207.every h242)).and ((h160.every (h245.every (h257.call h256))).and (h160.every h304))
    let h309 := (h50.every h158).and ((h160.every (h162.every (h165.every (h168.every (h171.every h201))))).and h307)
    let h313 := h110.and ((h50.every h116).and (h123.and ((h50.every (h66.every (h126.every h144))).and h309)))
    let h318 := (h11.lam (h13.lam (h16.lam h45))).call (h10.lam ((h51.every h63).and (h87.and (h99.and h313))))
    refine Live.close (Live.congr (h2.lam h318) ?_)
    intro _
    funext b0 b1 b2 b3
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Desk.Run b0) ⟨(@TreeColors.Desk.Run.reset b0), (@TreeColors.Desk.Run.ask b0),
        (@TreeColors.Desk.Run.inc b0), (@TreeColors.Desk.Run.dec b0), (@TreeColors.Desk.Run.dup b0),
        (@TreeColors.Desk.Run.del b0), (@TreeColors.Desk.Run.swap b0), (@TreeColors.Desk.Run.sub b0),
        (@TreeColors.Desk.Run.seq b0), (@TreeColors.Desk.Run.call b0), (@TreeColors.Desk.Run.done b0),
        (@TreeColors.Desk.Run.more b0)⟩
    intro m r
    rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
    induction m with
    | @reset x0 => exact h0 x0
    | @ask x0 x1 => exact h1 x0 x1
    | @inc x0 x1 => exact h2 x0 x1
    | @dec x0 x1 => exact h3 x0 x1
    | @dup x0 x1 => exact h4 x0 x1
    | @del x0 x1 => exact h5 x0 x1
    | @swap x0 x1 x2 => exact h6 x0 x1 x2
    | @sub x0 x1 x2 => exact h7 x0 x1 x2
    | @seq x0 x1 x2 x3 x4 _x5 _x6 ih0 ih1 => exact h8 x0 x1 x2 x3 x4 ih0 ih1
    | @call x0 x1 x2 x3 _x4 ih0 => exact h9 x0 x1 x2 x3 ih0
    | @done x0 x1 => exact h10 x0 x1
    | @more x0 x1 x2 x3 x4 _x5 _x6 ih0 ih1 => exact h11 x0 x1 x2 x3 x4 ih0 ih1
  decide

theorem Built.sim_Desk_Solves : Built (@TreeColors.Desk.Solves) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.sim_Desk_Cmd.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h16 := ((h4.here).down h6).down h8
    let h17 := ((Built.sim_Desk_Run.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h16
    let h18 := Area.nat.localize h8.plus
    let h19 := Live.cons h18
    let h22 := Live.nil h18
    let h28 := h8.lam ((h17.call ((h19.call ((h6.here).down h8)).call h22)).call ((h19.call (h8.here)).call h22))
    exact Live.close (h2.lam (h4.lam (h6.lam h28)))
  decide

theorem Built.sim_Desk_Spectrum : Built (@TreeColors.Desk.Spectrum) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Desk_Cmd.localize h6.plus
    let h9 := h8.here
    let h18 := ((h4.here).down h6).down h8
    let h19 := ((Built.mul.localize h8.plus).call (Live.nat 2 h8.plus)).call h18
    let h20 := ((Built.upto.localize h8.plus).call ((Built.sim_Desk_depth.localize h8.plus).call h9)).call h19
    let h26 := ((Built.sim_Desk_Solves.localize h8.plus).call ((((h2.here).down h4).down h6).down h8)).call h9
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.any (h20.and ((h26.call h18).call ((h6.here).down h8)))))))
  decide

theorem Built.sim_Trials_answers : Built (@TreeColors.Trials.answers) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h11 := h10.here
    let h17 := (Built.sim_Desk_Run.localize h10.plus).call (((((h2.here).down h4).down h6).down h8).down h10)
    let h21 := Area.nat.localize h10.plus
    let h22 := Live.cons h21
    let h29 := Live.nil h21
    let h31 := (h22.call ((((h4.here).down h6).down h8).down h10)).call ((h22.call ((h8.here).down h10)).call h29)
    let h39 := ((Built.less.localize h10.plus).call (Live.nat 0 h10.plus)).call h11
    let h41 := h10.any ((((h17.call (((h6.here).down h8).down h10)).call h31).call ((h22.call h11).call h29)).and h39)
    exact Live.close (h2.lam (h4.lam (h6.lam (h8.lam h41))))
  decide

theorem Built.sim_Trials_testable : Built (@TreeColors.Trials.testable) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.sim_Desk_Cmd.localize h4.plus
    let h7 := h6.here
    let h15 := (h4.here).down h6
    let h16 := ((Built.mul.localize h6.plus).call (Live.nat 2 h6.plus)).call h15
    let h17 := ((Built.upto.localize h6.plus).call ((Built.sim_Desk_depth.localize h6.plus).call h7)).call h16
    let h18 := Area.nat.localize h6.plus
    let h20 := Area.nat.localize h18.plus
    let h27 := (Built.sim_Desk_Run.localize h20.plus).call (((((h2.here).down h4).down h6).down h18).down h20)
    let h31 := Area.nat.localize h20.plus
    let h32 := Live.cons h31
    let h38 := Live.nil h31
    let h40 := (h32.call ((h15.down h18).down h20)).call ((h32.call ((h18.here).down h20)).call h38)
    let h45 := h20.any (((h27.call ((h7.down h18).down h20)).call h40).call ((h32.call (h20.here)).call h38))
    exact Live.close (h2.lam (h4.lam (h6.lam (h17.and (h18.every h45)))))
  decide

theorem Built.sim_Trials_enough : Built (@TreeColors.Trials.enough) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.sim_Desk_Cmd.localize h6.plus
    let h10 := Area.sim_Desk_Cmd.localize h8.plus
    let h11 := h10.here
    let h16 := ((((h2.here).down h4).down h6).down h8).down h10
    let h20 := (((h4.here).down h6).down h8).down h10
    let h21 := ((Built.sim_Trials_testable.localize h10.plus).call h16).call h20
    let h22 := (h8.here).down h10
    let h25 := Area.nat.localize h10.plus
    let h26 := h25.here
    let h37 := ((Built.sim_Trials_answers.localize h25.plus).call (h16.down h25)).call (h20.down h25)
    let h44 := ((h37.call (h22.down h25)).call h26).iff ((h37.call (h11.down h25)).call h26)
    let h45 := (((Built.less.localize h25.plus).call h26).call ((((h6.here).down h8).down h10).down h25)).imp h44
    let h52 := h8.every (h10.every ((h21.call h22).imp ((h21.call h11).imp ((h25.every h45).imp (h25.every h44)))))
    exact Live.close (h2.lam (h4.lam (h6.lam h52)))
  decide

theorem Built.sim_Trials_length : Built (@TreeColors.Trials.length) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h10 := ((Built.sim_Trials_enough.localize h4.plus).call ((h2.here).down h4)).call (h4.here)
    exact Live.close (h2.lam (h4.lam ((Built.mini.localize h4.plus).call h10)))
  decide

theorem Built.sim_Trials_run : Built (@TreeColors.Trials.run) (1000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_CircuitTowers_moves.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Trials_length.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_Clocks_asks : Built (@TreeColors.Clocks.asks) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h16 := (h4.here).down h6
    let h18 := (((Built.sim_Desk_Spectrum.localize h6.plus).call (((h2.here).down h4).down h6)).call h16).call h7
    let h22 := h2.lam (h4.lam (h6.lam ((((Built.less.localize h6.plus).call (Live.nat 0 h6.plus)).call h7).and h18)))
    exact Live.close h22
  decide

theorem Built.sim_Clocks_displays : Built (@TreeColors.Clocks.displays) (1000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h30 := ((Built.mod.localize h11.plus).call h12).call ((((h4.here).down h6).down h9).down h11)
    let h31 := (((h9.here).down h11).call ((((((h2.here).down h4).down h6).down h9).down h11).call h12)).is h30
    let h33 := h11.every ((((Built.upto.localize h11.plus).call (((h6.here).down h9).down h11)).call h12).imp h31)
    exact Live.close (h2.lam (h4.lam (h6.any (h9.any h33))))
  decide

theorem Built.sim_Clocks_serves : Built (@TreeColors.Clocks.serves) (10000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.arr h8
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h14 := (h9.here).down h11
    let h20 := h11.every (((Built.less.localize h11.plus).call (h14.call h12)).call (((h6.here).down h9).down h11))
    let h21 := Area.nat.localize h11.plus
    let h22 := h21.here
    let h23 := h14.down h21
    let h24 := h12.down h21
    let h28 := Built.add.localize h21.plus
    let h30 := Live.nat 1 h21.plus
    let h36 := (h23.call ((h28.call h24).call h30)).is (h23.call ((h28.call h22).call h30))
    let h45 := (Built.sim_Clocks_asks.localize h11.plus).call (((((h2.here).down h4).down h6).down h9).down h11)
    let h53 := ((Built.sim_Clocks_displays.localize h11.plus).call h14).call h12
    let h55 := h11.every (((h45.call ((((h4.here).down h6).down h9).down h11)).call h12).imp h53)
    let h58 := h9.lam (h20.and ((h11.every (h21.every (((h23.call h24).is (h23.call h22)).imp h36))).and h55))
    exact Live.close (h2.lam (h4.lam (h6.lam h58)))
  decide

theorem Built.sim_Clocks_price : Built (@TreeColors.Clocks.price) (100000000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h7 := Area.nat.localize h4.plus
    let h9 := Area.nat.localize h7.plus
    let h10 := h9.arr h9
    let h18 := ((h4.here).down h7).down h10
    let h19 := ((Built.sim_Clocks_serves.localize h10.plus).call ((((h2.here).down h4).down h7).down h10)).call h18
    let h25 := (Built.mini.localize h4.plus).call (h7.lam (h10.any ((h19.call ((h7.here).down h10)).call (h10.here))))
    exact Live.close (h2.lam (h4.lam h25))
  decide

theorem Built.sim_Clocks_run : Built (@TreeColors.Clocks.run) (1000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_Trials_run.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Clocks_price.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_seventyEighthEntry : Built (@TreeColors.seventyEighthEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventySeventhEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Trials_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_seventyNinthEntry : Built (@TreeColors.seventyNinthEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_seventyEighthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Clocks_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 752 in
theorem victory79 : 2^TreeColors.seventyNinthEntry < capacitor :=
  affordable Built.sim_seventyNinthEntry (q:=376) (by decide) (by decide)

end
end Kinetic
