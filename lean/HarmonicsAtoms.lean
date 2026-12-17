import HarmonicsAlphabet

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_single {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (bundle (buses Clock) (fixedAt Point.{2})) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.single) 130 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h3 := (Form.num.list).pair Form.point
    let h6 := Form.space.map (h1.map (h3.map Form.truth))
    let h7 := e.with h6
    let h8 := h7.with Form.space
    let h9 := h8.with h1
    let h10 := h3.list
    let h11 := h9.with h10
    let h12 := h11.with h3
    let h13 := h12.with h10
    let h18 := (h3.here h11).under h10
    let h32 := ((((Form.space.here h7).under h1).under h10).under h3).under h10
    let h37 := (((h1.here h8).under h10).under h3).under h10
    let h39 := ((((((((h6.here e).under Form.space).under h1).under h10).under h3).under h10).ap h32).ap h37).ap h18
    let h42 := h3.some (h10.some (((((h10.here h9).under h3).under h10).test (h18.cons (h10.here h12))).and h39))
    let h44 := h10.map Form.truth
    let h46 := h1.map h44
    let h48 := Form.space.map h46
    exact (h6.abstract h48 (Form.space.abstract h46 (h1.abstract h44 (h10.abstract Form.truth h42))))
  decide

theorem Gate.q_double {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (bundle (buses Clock) (fixedAt Point.{2})) (wires (bundle (buses Clock) (fixedAt Point.{2})) Flag)) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.double) 150 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h4 := h2.map (h2.map Form.truth)
    let h7 := Form.num.map Form.bit
    let h8 := ((e.with h4).with Form.space).with h7
    let h9 := h2.list
    let h10 := h8.with h9
    let h11 := h10.with h2
    let h12 := h11.with h2
    let h13 := h12.with h9
    let h20 := ((h2.here h10).under h2).under h9
    let h22 := (h2.here h11).under h9
    let h35 := ((((((((h4.here e).under Form.space).under h7).under h9).under h2).under h2).under h9).ap h20).ap h22
    let h36 := (((((h9.here h8).under h2).under h2).under h9).test (h20.cons (h22.cons (h9.here h12)))).and h35
    let h41 := h9.map Form.truth
    let h43 := h7.map h41
    let h44 := Form.space.abstract h43 (h7.abstract h41 (h9.abstract Form.truth (h2.some (h2.some (h9.some h36)))))
    exact (h4.abstract (Form.space.map h43) h44)
  decide

theorem Gate.q_triple {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (bundle (buses Clock) (fixedAt Point.{2})) (wires (bundle (buses Clock) (fixedAt Point.{2})) (wires (bundle (buses Clock) (fixedAt Point.{2})) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.triple) 170 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h5 := h2.map (h2.map (h2.map Form.truth))
    let h8 := Form.num.map Form.bit
    let h9 := ((e.with h5).with Form.space).with h8
    let h10 := h2.list
    let h11 := h9.with h10
    let h12 := h11.with h2
    let h13 := h12.with h2
    let h14 := h13.with h2
    let h15 := h14.with h10
    let h24 := (((h2.here h11).under h2).under h2).under h10
    let h27 := ((h2.here h12).under h2).under h10
    let h29 := (h2.here h13).under h10
    let h33 := h24.cons (h27.cons (h29.cons (h10.here h14)))
    let h42 := (((((((h5.here e).under Form.space).under h8).under h10).under h2).under h2).under h2).under h10
    let h45 := ((h42.ap h24).ap h27).ap h29
    let h48 := h2.some (h10.some (((((((h10.here h9).under h2).under h2).under h2).under h10).test h33).and h45))
    let h52 := h10.map Form.truth
    let h54 := h8.map h52
    let h55 := Form.space.abstract h54 (h8.abstract h52 (h10.abstract Form.truth (h2.some (h2.some h48))))
    exact (h5.abstract (Form.space.map h54) h55)
  decide

theorem Gate.q_hasTag {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses Clock) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.hasTag) 240 := by
  apply Gate.grow
  · let h1 := Form.num.list
    let h2 := e.with h1
    let h5 := Form.num.map Form.bit
    let h6 := (h2.with Form.space).with h5
    let h7 := h1.pair Form.point
    let h8 := h6.with h7
    let h16 := h7.abstract Form.truth (((h7.here h6).first).test ((((h1.here e).under Form.space).under h5).under h7))
    let h17 := h7.map Form.truth
    let h25 := Form.space.map (h5.map ((h7.list).map Form.truth))
    exact (h1.abstract h25 ((Gate.q_single h2).ap (Form.space.abstract (h5.map h17) (h5.abstract h17 h16))))
  decide

theorem Gate.q_identity {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.identity) 249 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h12 := h3.abstract (h3.map Form.truth) (h3.abstract Form.truth (((h3.here e).under h3).test (h3.here h4)))
    exact ((Gate.q_double e).ap h12)
  decide

theorem Gate.q_raised {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.raised) 258 := by
  apply Gate.grow
  · let h3 := Form.num.map Form.bit
    let h4 := (e.with Form.space).with h3
    let h6 := (Form.num.list).pair Form.point
    let h7 := h4.with h6
    let h15 := (h6.here h4).test (((Gate.nat 2 h7).cons (Gate.nil Form.num h7)).pair ((Gate.trueVal h7).assertion))
    let h17 := h6.map Form.truth
    let h21 := (Gate.q_single e).ap (Form.space.abstract (h3.map h17) (h3.abstract h17 (h6.abstract Form.truth h15)))
    exact h21
  decide

theorem Gate.q_zero {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.zero) 267 := by
  apply Gate.grow
  · let h3 := Form.num.map Form.bit
    let h4 := (e.with Form.space).with h3
    let h6 := (Form.num.list).pair Form.point
    let h7 := h4.with h6
    let h15 := (h6.here h4).test (((Gate.nat 1 h7).cons (Gate.nil Form.num h7)).pair ((Gate.nat 0 h7).natural))
    let h17 := h6.map Form.truth
    let h21 := (Gate.q_single e).ap (Form.space.abstract (h3.map h17) (h3.abstract h17 (h6.abstract Form.truth h15)))
    exact h21
  decide

theorem Gate.q_nextTo {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.nextTo) 276 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h6 := h5.with Form.num
    let h10 := Gate.nat 1 h6
    let h12 := h10.cons (Gate.nil Form.num h6)
    let h13 := Form.num.here h5
    let h24 := ((h3.here h4).under Form.num).test (h12.pair ((((Gate.l_add h6).ap h13).ap h10).natural))
    let h26 := Form.num.some (((((h3.here e).under h3).under Form.num).test (h12.pair (h13.natural))).and h24)
    exact ((Gate.q_double e).ap (h3.abstract (h3.map Form.truth) (h3.abstract Form.truth h26)))
  decide

theorem Gate.q_lit {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.lit) 285 := by
  apply Gate.grow
  · let h2 := e.with Form.space
    let h3 := Form.num.map Form.bit
    let h4 := h2.with h3
    let h6 := (Form.num.list).pair Form.point
    let h7 := h4.with h6
    let h8 := h7.with Form.num
    let h14 := Form.num.here h7
    let h17 := ((h6.here h4).under Form.num).test (((Gate.nat 1 h8).cons (Gate.nil Form.num h8)).pair (h14.natural))
    let h25 := Form.num.some (h17.and (((((h3.here h2).under h6).under Form.num).ap h14).test (Gate.trueBit h8)))
    let h27 := h6.map Form.truth
    let h31 := (Gate.q_single e).ap (Form.space.abstract (h3.map h27) (h3.abstract h27 (h6.abstract Form.truth h25)))
    exact h31
  decide

theorem Gate.q_owner {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.owner) 294 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h6 := h5.with Form.element
    let h11 := Gate.nil Form.num h6
    let h13 := Form.element.here h5
    let h24 := ((h3.here h4).under Form.element).test (((Gate.nat 3 h6).cons h11).pair ((h13.base).object))
    let h25 := ((((h3.here e).under h3).under Form.element).test (((Gate.nat 4 h6).cons h11).pair (h13.item))).and h24
    let h30 := (Gate.q_double e).ap (h3.abstract (h3.map Form.truth) (h3.abstract Form.truth (Form.element.some h25)))
    exact h30
  decide

theorem Gate.q_ownerUp {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.ownerUp) 303 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h6 := h5.with Form.member
    let h11 := Gate.nil Form.num h6
    let h13 := Form.member.here h5
    let h16 := (((h3.here e).under h3).under Form.member).test (((Gate.nat 6 h6).cons h11).pair (h13.higher))
    let h25 := h16.and (((h3.here h4).under Form.member).test (((Gate.nat 5 h6).cons h11).pair ((h13.fiber).level)))
    let h30 := (Gate.q_double e).ap (h3.abstract (h3.map Form.truth) (h3.abstract Form.truth (Form.member.some h25)))
    exact h30
  decide

theorem Gate.q_call {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.call) 312 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h9 := ((h3.here e).under h3).under h3
    let h13 := (h3.here h4).under h3
    let h16 := h3.here h5
    let h23 := (h9.second).probed (h13.second) (h16.second)
    let h24 := ((h9.first).test (((Gate.q_hom (h5.with h3)).ap (h13.first)).ap (h16.first))).and h23
    let h26 := h3.map Form.truth
    exact ((Gate.q_triple e).ap (h3.abstract (h3.map h26) (h3.abstract h26 (h3.abstract Form.truth h24))))
  decide

theorem Gate.q_blank {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.blank) 650 := by
  apply Gate.grow
  · let h3 := Form.num.map Form.bit
    let h4 := (e.with Form.space).with h3
    let h5 := Form.num.list
    let h6 := h5.pair Form.point
    let h7 := h4.with h6
    let h8 := h7.with h5
    let h9 := h8.with Form.space
    let h11 := h5.map (Form.space.map Form.truth)
    let h19 := (((((Form.space.here e).under h3).under h6).under h5).under Form.space).under h11
    let h21 := h11.here h9
    let h24 := (h5.here h7).under Form.space
    let h27 := Form.space.here h8
    let h30 := (((Gate.q_closed (h9.with h11)).ap h19).ap h21).imp ((h21.ap (h24.under h11)).ap (h27.under h11))
    let h39 := (((h6.here h4).under h5).under Form.space).test (((Gate.q_many h9).ap h24).pair (h27.emptyBus))
    let h44 := h6.map Form.truth
    let h45 := h3.abstract h44 (h6.abstract Form.truth (h5.some (Form.space.some ((h11.every h30).and h39))))
    exact ((Gate.q_single e).ap (Form.space.abstract (h3.map h44) h45))
  decide

theorem Gate.q_moreWords {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))) e (fun _ _ => @FlatTables.moreWords) 360 := by
  apply Gate.grow
  · let h3 := (Form.num.list).pair Form.point
    let h4 := e.with h3
    let h5 := h4.with h3
    let h8 := (h3.here h4).under h3
    let h13 := ((h3.here e).under h3).under h3
    let h15 := (Gate.q_many (h5.with h3)).ap (h13.first)
    let h17 := h3.here h5
    let h25 := ((h8.first).test h15).and (((h17.first).test h15).and ((h13.second).linked (h8.second) (h17.second)))
    let h27 := h3.map Form.truth
    exact ((Gate.q_triple e).ap (h3.abstract (h3.map h27) (h3.abstract h27 (h3.abstract Form.truth h25))))
  decide

theorem Gate.q_basic {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(buses (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.basic) 680 := by
  apply Gate.grow
  · let h17 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h21 := (Gate.q_ownerUp e).cons ((Gate.q_blank e).cons ((Gate.q_moreWords e).cons (Gate.nil h17 e)))
    let h25 := (Gate.q_zero e).cons ((Gate.q_nextTo e).cons ((Gate.q_lit e).cons ((Gate.q_owner e).cons h21)))
    exact ((Gate.q_identity e).cons ((Gate.q_call e).cons ((Gate.q_raised e).cons h25)))
  decide

theorem Gate.q_initial {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(buses (buses Clock))) e (fun _ _ => @FlatTables.initial) 50 := by
  apply Gate.grow
  · let h2 := Gate.nil Form.num e
    let h19 := ((Gate.nat 5 e).cons h2).cons (((Gate.nat 6 e).cons h2).cons (Gate.nil (Form.num.list) e))
    let h22 := ((Gate.nat 2 e).cons h2).cons (((Gate.nat 3 e).cons h2).cons (((Gate.nat 4 e).cons h2).cons h19))
    exact (((Gate.nat 0 e).cons h2).cons (((Gate.nat 1 e).cons h2).cons h22))
  decide

theorem Gate.q_typing {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses (buses Clock)) (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag))) e (fun _ _ => @FlatTables.typing) 480 := by
  apply Gate.grow
  · let h1 := Form.num.list
    let h2 := h1.list
    let h3 := e.with h2
    let h9 := Form.space.map ((Form.num.map Form.bit).map (((h1.pair Form.point).list).map Form.truth))
    let h10 := h3.with h9
    let h11 := h10.with h1
    let h18 := h1.here h10
    let h24 := ((h9.here h3).under h1).test ((Gate.q_hasTag h11).ap h18)
    let h25 := (((Gate.l_member h11 (h1.fix (by decide))).ap (((h2.here e).under h9).under h1)).ap h18).and h24
    exact (h2.abstract (h9.map Form.truth) (h9.abstract Form.truth (h1.some h25)))
  decide

theorem Gate.q_beginWith {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag)) e (fun _ _ => @FlatTables.beginWith) 700 := by
  apply Gate.grow
  · let h7 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h8 := e.with h7
    let h13 := h7.here e
    let h18 := ((Gate.q_typing h8).ap (Gate.q_initial h8)).ap h13
    let h20 := h7.abstract Form.truth ((((Gate.l_member h8 (h7.fix (by decide))).ap (Gate.q_basic h8)).ap h13).or h18)
    exact h20
  decide

theorem Gate.q_coarse {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag) (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag))) e (fun _ _ => @FlatTables.coarse) 780 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h4 := ((Form.num.list).pair Form.point).list
    let h7 := Form.space.map (h1.map (h4.map Form.truth))
    let h8 := h7.map Form.truth
    let h9 := e.with h8
    let h10 := h9.with h7
    let h11 := h10.with Form.space
    let h12 := h11.with h1
    let h13 := h12.with h4
    let h14 := h13.with Form.space
    let h15 := h14.with h1
    let h16 := h15.with h4
    let h17 := Gate.q_good h16
    let h23 := (((((Form.space.here h10).under h1).under h4).under Form.space).under h1).under h4
    let h28 := (((h4.here h12).under Form.space).under h1).under h4
    let h32 := ((Form.space.here h13).under h1).under h4
    let h34 := h4.here h15
    let h36 := h16.with h7
    let h44 := (((((((h8.here e).under h7).under Form.space).under h1).under h4).under Form.space).under h1).under h4
    let h46 := h7.here h16
    let h54 := ((((h1.here h11).under h4).under Form.space).under h1).under h4
    let h62 := (h1.here h14).under h4
    let h66 := ((h46.ap (h32.under h7)).ap (h62.under h7)).ap (h34.under h7)
    let h68 := ((h44.under h7).ap h46).imp ((((h46.ap (h23.under h7)).ap (h54.under h7)).ap (h28.under h7)).iff h66)
    let h76 := ((((((h7.here h9).under Form.space).under h1).under h4).under Form.space).under h1).under h4
    let h84 := (h7.every h68).imp ((((h76.ap h23).ap h54).ap h28).iff (((h76.ap h32).ap h62).ap h34))
    let h89 := Form.space.every (h1.every (h4.every (((h17.ap h23).ap h28).imp (((h17.ap h32).ap h34).imp h84))))
    exact (h8.abstract h8 (h7.abstract Form.truth (Form.space.every (h1.every (h4.every h89)))))
  decide

end
end Harmonics
