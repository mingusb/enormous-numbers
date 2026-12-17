import HarmonicsLengths

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_many {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses Clock) (buses Clock))) e (fun _ _ => @FlatTables.many) 40 := by
  apply Gate.grow
  · let h1 := Form.num.list
    exact (h1.abstract h1 ((Gate.nat 7 (e.with h1)).cons (h1.here e)))
  decide

theorem Gate.q_hom {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses Clock) (wires (buses Clock) (buses Clock)))) e (fun _ _ => @FlatTables.hom) 242 := by
  apply Gate.grow
  · let h1 := Form.num.list
    let h2 := e.with h1
    let h3 := h2.with h1
    let h5 := Form.num.fix (by decide)
    let h8 := (h1.here e).under h1
    let h14 := ((Gate.l_length h3 h5).ap h8).cons (((Gate.l_append h3 h5).ap h8).ap (h1.here h2))
    exact (h1.abstract (h1.map h1) (h1.abstract h1 ((Gate.nat 8 h3).cons h14)))
  decide

theorem Gate.q_closed {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (wires (buses Clock) (wires (fixedAt (Type 2)) Flag)) Flag))) e (fun _ _ => @FlatTables.closed) 460 := by
  apply Gate.grow
  · let h1 := e.with Form.space
    let h2 := Form.num.list
    let h4 := h2.map (Form.space.map Form.truth)
    let h5 := h1.with h4
    let h6 := h4.here h1
    let h7 := Gate.nat 0 h5
    let h8 := Gate.nil Form.num h5
    let h27 := h5.with Form.fam
    let h35 := ((Form.fam.here h5).object).home
    let h37 := Form.fam.every (((h6.under Form.fam).ap ((Gate.nat 3 h27).cons (Gate.nil Form.num h27))).ap h35)
    let h38 := h5.with Form.element
    let h46 := ((Form.element.here h5).item).home
    let h47 := ((h6.under Form.element).ap ((Gate.nat 4 h38).cons (Gate.nil Form.num h38))).ap h46
    let h49 := h5.with Form.classOf
    let h57 := ((Form.classOf.here h5).level).home
    let h58 := ((h6.under Form.classOf).ap ((Gate.nat 5 h49).cons (Gate.nil Form.num h49))).ap h57
    let h60 := h5.with Form.member
    let h68 := ((Form.member.here h5).higher).home
    let h70 := Form.member.every (((h6.under Form.member).ap ((Gate.nat 6 h60).cons (Gate.nil Form.num h60))).ap h68)
    let h71 := h5.with h2
    let h72 := h71.with Form.space
    let h74 := (h6.under h2).under Form.space
    let h76 := (h2.here h5).under Form.space
    let h78 := Form.space.here h71
    let h86 := Form.space.every (((h74.ap h76).ap h78).imp ((h74.ap ((Gate.q_many h72).ap h76)).ap (h78.series)))
    let h88 := h72.with h2
    let h91 := (h74.under h2).under Form.space
    let h93 := (h76.under h2).under Form.space
    let h96 := (h78.under h2).under Form.space
    let h99 := (h2.here h72).under Form.space
    let h101 := Form.space.here h88
    let h108 := (h91.ap (((Gate.q_hom (h88.with Form.space)).ap h93).ap h99)).ap (h96.hom h101)
    let h112 := h2.every (Form.space.every (((h91.ap h93).ap h96).imp (((h91.ap h99).ap h101).imp h108)))
    let h117 := (Form.classOf.every h58).and (h70.and ((h2.every h86).and (h2.every (Form.space.every h112))))
    let h119 := h37.and ((Form.element.every h47).and h117)
    let h120 := ((h6.ap ((Gate.nat 2 h5).cons h8)).ap (((Gate.trueVal h5).assertion).home)).and h119
    let h121 := ((h6.ap ((Gate.nat 1 h5).cons h8)).ap ((h7.natural).home)).and h120
    let h123 := h4.abstract Form.truth (((h6.ap (h7.cons h8)).ap ((Form.space.here e).under h4)).and h121)
    exact (Form.space.abstract (h4.map Form.truth) h123)
  decide

theorem Gate.q_admissible {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (bundle (buses Clock) (fixedAt Point.{2})) Flag))) e (fun _ _ => @FlatTables.admissible) 520 := by
  apply Gate.grow
  · let h1 := e.with Form.space
    let h2 := Form.num.list
    let h3 := h2.pair Form.point
    let h4 := h1.with h3
    let h6 := h2.map (Form.space.map Form.truth)
    let h13 := h6.here h4
    let h16 := (h3.here h1).under h6
    let h21 := (h13.ap (h16.first)).ap ((h16.second).home)
    let h23 := h6.every ((((Gate.q_closed (h4.with h6)).ap (((Form.space.here e).under h3).under h6)).ap h13).imp h21)
    exact (Form.space.abstract (h3.map Form.truth) (h3.abstract Form.truth h23))
  decide

theorem Gate.q_good {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt (Type 2)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) e (fun _ _ => @FlatTables.good) 600 := by
  apply Gate.grow
  · let h1 := e.with Form.space
    let h3 := (Form.num.list).pair Form.point
    let h4 := h3.list
    let h5 := h1.with h4
    let h6 := h5.with h3
    let h12 := h3.here h5
    let h19 := ((Gate.q_admissible h6).ap (((Form.space.here e).under h4).under h3)).ap h12
    let h21 := h3.every ((((Gate.l_member h6 (h3.fix (by decide))).ap ((h4.here h1).under h3)).ap h12).imp h19)
    exact (Form.space.abstract (h4.map Form.truth) (h4.abstract Form.truth h21))
  decide

end
end Harmonics
