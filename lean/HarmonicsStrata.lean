import StrataThreshold

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.st_levels {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires Clock (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))) e (fun _ _ => @Strata.levels) 300 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h7 := h4.map (h3.map (Form.num.map h3))
    let h8 := e.with h7
    let h9 := h8.with h4
    let h10 := h9.with h3
    let h13 := ((h7.here e).under h4).under h3
    let h15 := (h4.here h8).under h3
    let h17 := h3.here h9
    let h24 := h10.with Form.num
    let h26 := h15.under Form.num
    let h29 := ((h13.under Form.num).ap h26).ap (h17.under Form.num)
    let h30 := Form.num.here h10
    let h38 := h4.every (h3.every (Form.num.every ((h29.ap (h30.succ)).test (h26.ap (h29.ap h30)))))
    refine h7.solve ((h4.every (h3.every ((((h13.ap h15).ap h17).ap (Gate.nat 0 h10)).test h17))).and h38) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Strata.levels.eq_2,b,← h]
    rintro rfl
    exact ⟨Strata.levels.eq_1,Strata.levels.eq_2⟩
  decide

theorem Gate.st_ring {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) e (fun _ _ => @Strata.ring) 1150 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := e.with h4
    let h6 := h5.with h3
    let h7 := h6.with h2
    let h8 := h7.with h1
    let h16 := (Gate.st_levels (h8.with Form.num)).ap (((((h4.here e).under h3).under h2).under h1).under Form.num)
    let h23 := (h1.here h7).under Form.num
    let h24 := Form.num.here h8
    let h29 := ((h2.here h6).under h1).under Form.num
    let h32 := ((((h16.ap ((((h3.here h5).under h2).under h1).under Form.num)).ap (h23.ap h24)).ap h29).ap h23).ap h24
    exact (h4.abstract h4 (h3.abstract h3 (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num h32)))))
  decide

theorem Gate.st_peak {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Strata.peak) 1300 := by
  apply Gate.grow
  · let h1 := Gate.st_ring e
    let h2 := Gate.sp_chorus e
    exact (((h1.ap (h1.ap h2)).ap (h2.ap (Gate.cad_sweep e))).ap (Gate.cad_flight e))
  decide

theorem Gate.st_threshold {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Strata.threshold) 1450 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h14 := Gate.nat 2 h3
    let h15 := ((Gate.l_add h3).ap (((Gate.st_peak h3).ap ((Gate.sp_roof h3).ap h5)).ap (Form.num.here h2))).ap h14
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap h15)))
  decide

theorem Gate.st_pass {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Strata.pass Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h20 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h21 := ((Gate.st_threshold h4).ap h6).ap h20
    let h22 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h21
    let h26 := Form.num.map Form.truth
    exact (Form.num.abstract h26 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h22))))
  decide

end
end Harmonics
