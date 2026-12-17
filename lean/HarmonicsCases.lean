import HarmonicsLayers

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_agrees {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires Clock (fixedAt Bool)) (wires (wires Clock (fixedAt Bool)) Flag)))) e (fun _ _ => @Census.agrees) 260 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := Form.num.map Form.bit
    let h3 := h1.with h2
    let h4 := h3.with h2
    let h7 := Form.num.here h4
    let h13 := ((Gate.l_lt (h4.with Form.num)).ap h7).ap ((((Form.num.here e).under h2).under h2).under Form.num)
    let h22 := h13.imp (((((h2.here h1).under h2).under Form.num).ap h7).test (((h2.here h3).under Form.num).ap h7))
    let h25 := h2.map Form.truth
    exact (Form.num.abstract (h2.map h25) (h2.abstract h25 (h2.abstract Form.truth (Form.num.every h22))))
  decide

theorem Gate.q_localTest {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock (fixedAt Bool)) Flag) Flag)) e (fun _ _ => @Census.localTest) 430 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := h1.map Form.truth
    let h3 := e.with h2
    let h4 := h3.with h1
    let h5 := h4.with Form.num
    let h13 := ((h1.here h3).under Form.num).under h1
    let h15 := h1.here h5
    let h20 := (((h2.here e).under h1).under Form.num).under h1
    let h23 := (h20.ap h13).iff (h20.ap h15)
    let h25 := h1.every (((((Gate.q_agrees (h5.with h1)).ap ((Form.num.here h4).under h1)).ap h13).ap h15).imp h23)
    exact (h2.abstract Form.truth (h1.every (Form.num.some h25)))
  decide

theorem Gate.q_switchAt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock (fixedAt Bool)) (wires Clock (wires Clock (fixedAt Bool))))) e (fun _ _ => @Census.switchAt) 180 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h4 := h3.with Form.num
    let h7 := Form.num.here h3
    let h12 := (((h1.here e).under Form.num).under Form.num).ap h7
    let h15 := Form.num.abstract Form.bit ((((Form.num.here h2).under Form.num).test h7).ite (h12.toggle) h12)
    exact (h1.abstract (Form.num.map h1) (Form.num.abstract h1 h15))
  decide

theorem Gate.q_labels {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock (fixedAt Bool)) Flag) (wires (wires Clock (fixedAt Bool)) (wires Clock Flag)))) e (fun _ _ => @Census.labels) 240 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := h1.map Form.truth
    let h3 := e.with h2
    let h4 := h3.with h1
    let h8 := ((h2.here e).under h1).under Form.num
    let h11 := (h1.here h3).under Form.num
    let h18 := ((h8.ap (((Gate.q_switchAt (h4.with Form.num)).ap h11).ap (Form.num.here h4))).iff (h8.ap h11)).neg
    let h20 := Form.num.map Form.truth
    exact (h2.abstract (h1.map h20) (h1.abstract h20 (Form.num.abstract Form.truth h18)))
  decide

theorem Gate.q_realizes {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires Clock (fixedAt Bool)) Flag) Flag) (wires (wires Clock Flag) Flag))) e (fun _ _ => @Census.realizes) 570 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := h1.map Form.truth
    let h3 := h2.map Form.truth
    let h4 := e.with h3
    let h5 := Form.num.map Form.truth
    let h6 := h4.with h5
    let h7 := h6.with h2
    let h8 := h7.with h1
    let h14 := (h2.here h6).under h1
    let h23 := Form.num.here h8
    let h31 := (((Gate.q_labels (h8.with Form.num)).ap (h14.under Form.num)).ap ((h1.here h7).under Form.num)).ap h23
    let h33 := Form.num.every ((((((h5.here h4).under h2).under h1).under Form.num).ap h23).iff h31)
    let h35 := (((((h3.here e).under h5).under h2).under h1).ap h14).and (((Gate.q_localTest h8).ap h14).and h33)
    exact (h3.abstract (h5.map Form.truth) (h5.abstract Form.truth (h2.some (h1.some h35))))
  decide

theorem Gate.q_shattered {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires Clock (fixedAt Bool)) Flag) Flag) (wires Clock Flag))) e (fun _ _ => @Census.shattered) 760 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h3 := (h1.map Form.truth).map Form.truth
    let h4 := e.with h3
    let h5 := h4.with Form.num
    let h6 := Form.num.map Form.num
    let h7 := h5.with h6
    let h8 := h7.with Form.num
    let h10 := Gate.l_lt (h8.with Form.num)
    let h12 := (Form.num.here h7).under Form.num
    let h15 := (Form.num.here h4).under h6
    let h17 := (h15.under Form.num).under Form.num
    let h19 := Form.num.here h8
    let h22 := h6.here h5
    let h24 := (h22.under Form.num).under Form.num
    let h30 := ((h10.ap h19).ap h17).imp (((h24.ap h12).test (h24.ap h19)).imp (h12.test h19))
    let h34 := h7.with h1
    let h35 := Form.num.map Form.truth
    let h36 := h34.with h35
    let h44 := h35.here h34
    let h45 := ((Gate.q_realizes h36).ap (((((h3.here e).under Form.num).under h6).under h1).under h35)).ap h44
    let h46 := h36.with Form.num
    let h48 := Form.num.here h36
    let h65 := ((((h1.here h7).under h35).under Form.num).ap h48).test (Gate.trueBit h46)
    let h66 := ((h44.under Form.num).ap ((((h22.under h1).under h35).under Form.num).ap h48)).iff h65
    let h68 := Form.num.every ((((Gate.l_lt h46).ap h48).ap (((h15.under h1).under h35).under Form.num)).imp h66)
    let h71 := h1.every (h35.some (h45.and h68))
    let h73 := h6.some ((Form.num.every (Form.num.every (((h10.ap h12).ap h17).imp h30))).and h71)
    exact (h3.abstract h35 (Form.num.abstract Form.truth h73))
  decide

theorem Gate.q_maximum {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock Flag)) e (fun _ _ => @FlatTables.maximum) 1370 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h5 := Form.num.here e
    let h7 := h1.with Form.num
    let h11 := Form.num.here h1
    let h17 := (((Gate.l_lt h7).ap (h5.under Form.num)).ap h11).neg
    let h19 := Form.num.every ((((Gate.q_shattered h7).ap (Gate.q_selected h7)).ap h11).imp h17)
    exact (Form.num.abstract Form.truth ((((Gate.q_shattered h1).ap (Gate.q_selected h1)).ap h5).and h19))
  decide

end
end Harmonics
