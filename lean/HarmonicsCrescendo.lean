import CrescendoDepth

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.cr_variations {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))) e (fun _ _ => @Crescendo.variations) 1650 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h6 := Form.num.map (h4.map h4)
    let h7 := e.with h6
    let h8 := h6.here e
    let h14 := h8.under Form.num
    let h15 := Form.num.here h7
    let h22 := Form.num.every ((h14.ap (h15.succ)).test ((Gate.su_cross (h7.with Form.num)).ap (h14.ap h15)))
    refine h6.solve (((h8.ap (Gate.nat 0 h7)).test (Gate.st_ring h7)).and h22) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [Crescendo.variations.eq_2,b,← h]
    rintro rfl
    exact ⟨Crescendo.variations.eq_1,Crescendo.variations.eq_2⟩
  decide

theorem Gate.cr_part {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Crescendo.part) 1870 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h5 := Gate.sp_chorus h1
    let h10 := Gate.cad_flight h1
    let h11 := ((((Gate.cr_variations h1).ap (Form.num.here e)).ap h5).ap (h5.ap (Gate.cad_sweep h1))).ap h10
    let h12 := Form.num.map Form.num
    exact (Form.num.abstract (h12.map h12) h11)
  decide

theorem Gate.cr_tune {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Crescendo.tune) 2030 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h6 := (h1.here e).under Form.num
    let h7 := Form.num.here h2
    let h12 := Form.num.abstract Form.num ((((Gate.cr_part (h2.with Form.num)).ap (h6.ap h7)).ap h6).ap h7)
    exact (h1.abstract h1 h12)
  decide

theorem Gate.cr_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Crescendo.height) 2190 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h14 := Gate.nat 2 h3
    let h15 := ((Gate.l_add h3).ap (((Gate.cr_tune h3).ap ((Gate.su_liftAt h3).ap h5)).ap (Form.num.here h2))).ap h14
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap h15)))
  decide

theorem Gate.cr_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Crescendo.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h23 := Gate.nat 1 h4
    let h24 := ((Gate.l_add h4).ap (((Gate.l_pow h4).ap (Gate.nat 2 h4)).ap ((Form.num.here h1).under h3))).ap h23
    let h25 := ((Gate.cr_height h4).ap h6).ap h24
    let h26 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h25
    let h30 := Form.num.map Form.truth
    exact (Form.num.abstract h30 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h26))))
  decide

end
end Harmonics
