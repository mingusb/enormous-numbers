import HarmonicsSequence

namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_start {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(buses (wires varying varying))) e (fun M i => @Etching.Frame.start M (s M i)) 1170 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h2 := Form.obj.here e
    let h7 := (z.dig).under Form.obj
    let h15 := h7.ap (((Gate.l_add h1).ap (((Gate.l_count z).under Form.obj).ap h2)).ap (Gate.nat 1 h1))
    let h28 := Gate.nil (Form.obj.map Form.obj) e
    let h29 := (Form.obj.abstract Form.obj ((Gate.l_small z).under Form.obj)).cons h28
    let h30 := (Form.obj.abstract Form.obj ((Gate.l_nats z).under Form.obj)).cons h29
    let h32 := (Gate.l_bundle z).cons ((Form.obj.abstract Form.obj (h7.ap (Gate.nat 0 h1))).cons h30)
    let h35 := (Gate.l_fst z).cons ((Gate.l_snd z).cons ((Form.obj.abstract Form.obj h15).cons h32))
    exact ((Form.obj.abstract Form.obj h2).cons h35)
  decide

theorem Gate.l_off {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires varying varying))) e (fun M i => @Etching.Frame.off M (s M i)) 1235 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with Form.obj
    let h10 := ((z.dig).under h1).under Form.obj
    let h12 := h10.ap (Gate.nat 1 h3)
    let h16 := h10.ap (Gate.nat 0 h3)
    let h17 := (((((h1.here e).under Form.obj).ap (Form.obj.here h2)).test h12).neg).ite h12 h16
    exact (h1.abstract h1 (Form.obj.abstract Form.obj h17))
  decide

theorem Gate.l_gather {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires varying varying))) e (fun M i => @Etching.Frame.gather M (s M i)) 1300 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with Form.obj
    let h17 := ((((z.join).under h1).under Form.obj).under Form.obj).ap ((Form.obj.here h2).under Form.obj)
    let h26 := ((((z.dig).under h1).under Form.obj).under Form.obj).ap (Gate.nat 1 (h3.with Form.obj))
    let h27 := ((((h1.here e).under Form.obj).under Form.obj).ap (h17.ap (Form.obj.here h3))).test h26
    let h29 := (((z.set).under h1).under Form.obj).ap (Form.obj.abstract Form.truth h27)
    exact (h1.abstract h1 (Form.obj.abstract Form.obj h29))
  decide

theorem Gate.l_unit {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires varying varying))) e (fun M i => @Etching.Frame.unit M (s M i)) 1365 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with Form.obj
    let h13 := ((h1.here e).under Form.obj).ap (Form.obj.here h2)
    let h14 := (((Gate.l_contains z).under h1).under Form.obj).ap h13
    let h16 := Form.obj.abstract Form.obj ((((Gate.l_select z).under h1).under Form.obj).ap h14)
    exact (h1.abstract h1 h16)
  decide

theorem Gate.l_bond {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.bond M (s M i)) 1430 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h12 := Form.obj.here h3
    let h14 := ((((z.join).under h1).under h1).under Form.obj).ap ((((h1.here e).under h1).under Form.obj).ap h12)
    let h20 := h1.abstract h1 (Form.obj.abstract Form.obj (h14.ap (((h1.here h2).under Form.obj).ap h12)))
    exact (h1.abstract (h1.map h1) h20)
  decide

theorem Gate.l_ramify {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.ramify M (s M i)) 1495 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h9 := h4.with Form.obj
    let h10 := h9.with Form.obj
    let h16 := (((((Gate.l_contains z).under h1).under h1).under Form.obj).under Form.obj).under Form.obj
    let h24 := ((Form.obj.here h3).under Form.obj).under Form.obj
    let h26 := h16.ap ((((((h1.here e).under h1).under Form.obj).under Form.obj).under Form.obj).ap h24)
    let h27 := Form.obj.here h9
    let h34 := (((((z.join).under h1).under h1).under Form.obj).under Form.obj).under Form.obj
    let h42 := ((((h1.here h2).under Form.obj).under Form.obj).under Form.obj).ap ((h34.ap h24).ap h27)
    let h48 := Form.obj.some ((h26.ap h27).and (((h34.ap h27).ap h42).test ((Form.obj.here h4).under Form.obj)))
    let h50 := ((((z.set).under h1).under h1).under Form.obj).ap (Form.obj.abstract Form.truth h48)
    exact (h1.abstract (h1.map h1) (h1.abstract h1 (Form.obj.abstract Form.obj h50)))
  decide

theorem Gate.l_sameAt {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.sameAt M (s M i)) 1560 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h8 := Form.obj.here h3
    let h13 := ((((h1.here e).under h1).under Form.obj).ap h8).test (((h1.here h2).under Form.obj).ap h8)
    let h17 := (((z.dig).under h1).under h1).under Form.obj
    let h23 := Form.obj.abstract Form.obj (h13.ite (h17.ap (Gate.nat 1 h4)) (h17.ap (Gate.nat 0 h4)))
    exact (h1.abstract (h1.map h1) (h1.abstract h1 h23))
  decide

theorem Gate.l_inAt {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.inAt M (s M i)) 1625 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h12 := Form.obj.here h3
    let h13 := (((h1.here e).under h1).under Form.obj).ap h12
    let h17 := ((h1.here h2).under Form.obj).ap h12
    let h22 := (((z.dig).under h1).under h1).under Form.obj
    let h24 := h22.ap (Gate.nat 1 h4)
    let h26 := h22.ap (Gate.nat 0 h4)
    let h27 := ((((((Gate.l_contains z).under h1).under h1).under Form.obj).ap h13).ap h17).ite h24 h26
    exact (h1.abstract (h1.map h1) (h1.abstract h1 (Form.obj.abstract Form.obj h27)))
  decide

theorem Gate.l_access {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying varying) (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.access M (s M i)) 1690 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := e.with (Form.obj.map Form.obj)
    let h3 := h2.with (Form.obj.map Form.obj)
    let h4 := h3.with Form.obj
    let h12 := Form.obj.here h3
    let h13 := (((h1.here e).under h1).under Form.obj).ap h12
    let h17 := ((h1.here h2).under Form.obj).ap h12
    let h18 := (((((Gate.l_read z).under h1).under h1).under Form.obj).ap h13).ap h17
    exact (h1.abstract (h1.map h1) (h1.abstract h1 (Form.obj.abstract Form.obj h18)))
  decide

theorem Gate.l_single {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(buses (wires (wires varying varying) (wires varying varying)))) e (fun M i => @Etching.Frame.single M (s M i)) 1755 := by
  apply Gate.grow
  · let h4 := Form.obj.map Form.obj
    let h8 := (Gate.l_gather z).cons ((Gate.l_unit z).cons (Gate.nil (h4.map h4) e))
    exact ((Gate.l_off z).cons h8)
  decide

theorem Gate.l_double {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(buses (wires (wires varying varying) (wires (wires varying varying) (wires varying varying))))) e (fun M i => @Etching.Frame.double M (s M i)) 1820 := by
  apply Gate.grow
  · let h2 := Form.obj.map Form.obj
    let h3 := e.with (Form.obj.map Form.obj)
    let h4 := h3.with (Form.obj.map Form.obj)
    let h5 := h4.with Form.obj
    let h13 := (((h2.here e).under h2).under Form.obj).ap (((h2.here h3).under Form.obj).ap (Form.obj.here h4))
    let h16 := h2.map h2
    let h25 := (Gate.l_inAt z).cons ((Gate.l_access z).cons (Gate.nil (h2.map h16) e))
    let h27 := (Gate.l_ramify z).cons ((Gate.l_sameAt z).cons h25)
    let h28 := (h2.abstract h16 (h2.abstract h2 (Form.obj.abstract Form.obj h13))).cons h27
    exact ((Gate.l_bond z).cons h28)
  decide

end
end Harmonics
