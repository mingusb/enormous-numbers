import CensusSequence

namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_start {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(series (arrows points points))) e (fun M i => @Etching.Frame.start M (s M i)) 1050 := by
  apply Visible.grow
  · let h1 := e.with points
    let h2 := Domain.obj.last e
    let h7 := (z.dig).under Domain.obj
    let h15 := h7.ap (((Visible.l_add h1).ap (((Visible.l_count z).under Domain.obj).ap h2)).ap (Visible.nat 1 h1))
    let h28 := Visible.nil (Domain.obj.arrow Domain.obj) e
    let h29 := (Domain.obj.abstract Domain.obj ((Visible.l_small z).under Domain.obj)).cons h28
    let h30 := (Domain.obj.abstract Domain.obj ((Visible.l_nats z).under Domain.obj)).cons h29
    let h32 := (Visible.l_bundle z).cons ((Domain.obj.abstract Domain.obj (h7.ap (Visible.nat 0 h1))).cons h30)
    let h35 := (Visible.l_fst z).cons ((Visible.l_snd z).cons ((Domain.obj.abstract Domain.obj h15).cons h32))
    exact ((Domain.obj.abstract Domain.obj h2).cons h35)
  decide

theorem Visible.l_off {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows points points))) e (fun M i => @Etching.Frame.off M (s M i)) 1115 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with points
    let h10 := ((z.dig).under h1).under Domain.obj
    let h12 := h10.ap (Visible.nat 1 h3)
    let h16 := h10.ap (Visible.nat 0 h3)
    let h17 := (((((h1.last e).under Domain.obj).ap (Domain.obj.last h2)).test h12).neg).ite h12 h16
    exact (h1.abstract h1 (Domain.obj.abstract Domain.obj h17))
  decide

theorem Visible.l_gather {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows points points))) e (fun M i => @Etching.Frame.gather M (s M i)) 1180 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with points
    let h17 := ((((z.join).under h1).under Domain.obj).under Domain.obj).ap ((Domain.obj.last h2).under Domain.obj)
    let h26 := ((((z.dig).under h1).under Domain.obj).under Domain.obj).ap (Visible.nat 1 (h3.with points))
    let h27 := ((((h1.last e).under Domain.obj).under Domain.obj).ap (h17.ap (Domain.obj.last h3))).test h26
    let h29 := (((z.set).under h1).under Domain.obj).ap (Domain.obj.abstract Domain.truth h27)
    exact (h1.abstract h1 (Domain.obj.abstract Domain.obj h29))
  decide

theorem Visible.l_unit {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows points points))) e (fun M i => @Etching.Frame.unit M (s M i)) 1245 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with points
    let h13 := ((h1.last e).under Domain.obj).ap (Domain.obj.last h2)
    let h14 := (((Visible.l_contains z).under h1).under Domain.obj).ap h13
    let h16 := Domain.obj.abstract Domain.obj ((((Visible.l_select z).under h1).under Domain.obj).ap h14)
    exact (h1.abstract h1 h16)
  decide

theorem Visible.l_bond {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.bond M (s M i)) 1310 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h12 := Domain.obj.last h3
    let h14 := ((((z.join).under h1).under h1).under Domain.obj).ap ((((h1.last e).under h1).under Domain.obj).ap h12)
    let h20 := h1.abstract h1 (Domain.obj.abstract Domain.obj (h14.ap (((h1.last h2).under Domain.obj).ap h12)))
    exact (h1.abstract (h1.arrow h1) h20)
  decide

theorem Visible.l_ramify {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.ramify M (s M i)) 1375 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h9 := h4.with points
    let h10 := h9.with points
    let h16 := (((((Visible.l_contains z).under h1).under h1).under Domain.obj).under Domain.obj).under Domain.obj
    let h24 := ((Domain.obj.last h3).under Domain.obj).under Domain.obj
    let h26 := h16.ap ((((((h1.last e).under h1).under Domain.obj).under Domain.obj).under Domain.obj).ap h24)
    let h27 := Domain.obj.last h9
    let h34 := (((((z.join).under h1).under h1).under Domain.obj).under Domain.obj).under Domain.obj
    let h42 := ((((h1.last h2).under Domain.obj).under Domain.obj).under Domain.obj).ap ((h34.ap h24).ap h27)
    let h48 := Domain.obj.some ((h26.ap h27).and (((h34.ap h27).ap h42).test ((Domain.obj.last h4).under Domain.obj)))
    let h50 := ((((z.set).under h1).under h1).under Domain.obj).ap (Domain.obj.abstract Domain.truth h48)
    exact (h1.abstract (h1.arrow h1) (h1.abstract h1 (Domain.obj.abstract Domain.obj h50)))
  decide

theorem Visible.l_sameAt {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.sameAt M (s M i)) 1440 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h8 := Domain.obj.last h3
    let h13 := ((((h1.last e).under h1).under Domain.obj).ap h8).test (((h1.last h2).under Domain.obj).ap h8)
    let h17 := (((z.dig).under h1).under h1).under Domain.obj
    let h23 := Domain.obj.abstract Domain.obj (h13.ite (h17.ap (Visible.nat 1 h4)) (h17.ap (Visible.nat 0 h4)))
    exact (h1.abstract (h1.arrow h1) (h1.abstract h1 h23))
  decide

theorem Visible.l_inAt {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.inAt M (s M i)) 1505 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h12 := Domain.obj.last h3
    let h13 := (((h1.last e).under h1).under Domain.obj).ap h12
    let h17 := ((h1.last h2).under Domain.obj).ap h12
    let h22 := (((z.dig).under h1).under h1).under Domain.obj
    let h24 := h22.ap (Visible.nat 1 h4)
    let h26 := h22.ap (Visible.nat 0 h4)
    let h27 := ((((((Visible.l_contains z).under h1).under h1).under Domain.obj).ap h13).ap h17).ite h24 h26
    exact (h1.abstract (h1.arrow h1) (h1.abstract h1 (Domain.obj.abstract Domain.obj h27)))
  decide

theorem Visible.l_access {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.access M (s M i)) 1570 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h12 := Domain.obj.last h3
    let h13 := (((h1.last e).under h1).under Domain.obj).ap h12
    let h17 := ((h1.last h2).under Domain.obj).ap h12
    let h18 := (((((Visible.l_read z).under h1).under h1).under Domain.obj).ap h13).ap h17
    exact (h1.abstract (h1.arrow h1) (h1.abstract h1 (Domain.obj.abstract Domain.obj h18)))
  decide

theorem Visible.l_single {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(series (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.single M (s M i)) 1635 := by
  apply Visible.grow
  · let h4 := Domain.obj.arrow Domain.obj
    let h8 := (Visible.l_gather z).cons ((Visible.l_unit z).cons (Visible.nil (h4.arrow h4) e))
    exact ((Visible.l_off z).cons h8)
  decide

theorem Visible.l_double {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(series (arrows (arrows points points) (arrows (arrows points points) (arrows points points))))) e (fun M i => @Etching.Frame.double M (s M i)) 1700 := by
  apply Visible.grow
  · let h2 := Domain.obj.arrow Domain.obj
    let h3 := e.with (arrows points points)
    let h4 := h3.with (arrows points points)
    let h5 := h4.with points
    let h13 := (((h2.last e).under h2).under Domain.obj).ap (((h2.last h3).under Domain.obj).ap (Domain.obj.last h4))
    let h16 := h2.arrow h2
    let h25 := (Visible.l_inAt z).cons ((Visible.l_access z).cons (Visible.nil (h2.arrow h16) e))
    let h27 := (Visible.l_ramify z).cons ((Visible.l_sameAt z).cons h25)
    let h28 := (h2.abstract h16 (h2.abstract h2 (Domain.obj.abstract Domain.obj h13))).cons h27
    exact ((Visible.l_bond z).cons h28)
  decide

end
end Census
