import ApogeeScale

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.ap_variations {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))))) e (fun _ _ => @Apogee.variations) 2360 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h7 := Form.num.map (h5.map h5)
    let h8 := e.with h7
    let h9 := h7.here e
    let h15 := h9.under Form.num
    let h16 := Form.num.here h8
    let h23 := Form.num.every ((h15.ap (h16.succ)).test ((Gate.or_beyond (h8.with Form.num)).ap (h15.ap h16)))
    refine h7.solve (((h9.ap (Gate.nat 0 h8)).test (Gate.su_cross h8)).and h23) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [Apogee.variations.eq_2,b,← h]
    rintro rfl
    exact ⟨Apogee.variations.eq_1,Apogee.variations.eq_2⟩
  decide

theorem Gate.ap_part {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Apogee.part) 2500 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h7 := Gate.sp_chorus h1
    let h10 := h7.ap (Gate.cad_sweep h1)
    let h12 := Gate.cad_flight h1
    let h13 := (((((Gate.ap_variations h1).ap (Form.num.here e)).ap (Gate.st_ring h1)).ap h7).ap h10).ap h12
    let h14 := Form.num.map Form.num
    exact (Form.num.abstract (h14.map h14) h13)
  decide

theorem Gate.ap_tune {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Apogee.tune) 2645 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h6 := (h1.here e).under Form.num
    let h7 := Form.num.here h2
    let h12 := Form.num.abstract Form.num ((((Gate.ap_part (h2.with Form.num)).ap (h6.ap h7)).ap h6).ap h7)
    exact (h1.abstract h1 h12)
  decide

theorem Gate.ap_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Apogee.height) 2790 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h14 := Gate.nat 2 h3
    let h15 := ((Gate.l_add h3).ap (((Gate.ap_tune h3).ap ((Gate.or_height h3).ap h5)).ap (Form.num.here h2))).ap h14
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap h15)))
  decide

theorem Gate.ap_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Apogee.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h23 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h25 := ((Gate.ap_height h4).ap h6).ap (((Gate.l_pow h4).ap (Gate.nat 2 h4)).ap h23)
    let h26 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h25
    let h30 := Form.num.map Form.truth
    exact (Form.num.abstract h30 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h26))))
  decide

end
end Harmonics
