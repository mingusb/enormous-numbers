import OrbitRules

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.or_circuit {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires Clock (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))))) e (fun _ _ => @Orbit.circuit) 1960 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h6 := h5.map h5
    let h9 := h6.map (h5.map (Form.num.map h5))
    let h10 := e.with h9
    let h11 := h10.with h6
    let h12 := h11.with h5
    let h15 := ((h9.here e).under h6).under h5
    let h17 := (h6.here h10).under h5
    let h19 := h5.here h11
    let h26 := h12.with Form.num
    let h28 := h17.under Form.num
    let h31 := ((h15.under Form.num).ap h28).ap (h19.under Form.num)
    let h32 := Form.num.here h12
    let h40 := h6.every (h5.every (Form.num.every ((h31.ap (h32.succ)).test (h28.ap (h31.ap h32)))))
    refine h9.solve ((h6.every (h5.every ((((h15.ap h17).ap h19).ap (Gate.nat 0 h12)).test h19))).and h40) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Orbit.circuit.eq_2,b,← h]
    rintro rfl
    exact ⟨Orbit.circuit.eq_1,Orbit.circuit.eq_2⟩
  decide

theorem Gate.or_beyond {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))))) e (fun _ _ => @Orbit.beyond) 2290 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h6 := h5.map h5
    let h7 := e.with h6
    let h8 := h7.with h5
    let h9 := h8.with h4
    let h10 := h9.with h3
    let h11 := h10.with h2
    let h12 := h11.with h1
    let h21 := ((((((h6.here e).under h5).under h4).under h3).under h2).under h1).under Form.num
    let h28 := (((((h5.here h7).under h4).under h3).under h2).under h1).under Form.num
    let h31 := (h1.here h11).under Form.num
    let h32 := Form.num.here h12
    let h39 := ((((h4.here h8).under h3).under h2).under h1).under Form.num
    let h44 := (((h3.here h9).under h2).under h1).under Form.num
    let h48 := ((h2.here h10).under h1).under Form.num
    let h49 := ((((((Gate.or_circuit (h12.with Form.num)).ap h21).ap h28).ap (h31.ap h32)).ap h39).ap h44).ap h48
    let h55 := h3.abstract h3 (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num ((h49.ap h31).ap h32))))
    exact (h6.abstract h6 (h5.abstract h5 (h4.abstract h4 h55)))
  decide

theorem Gate.or_flight {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Orbit.flight) 2480 := by
  apply Gate.grow
  · let h1 := Gate.or_beyond e
    let h7 := Gate.sp_chorus e
    let h12 := Gate.cad_flight e
    let h13 := ((((h1.ap (h1.ap (Gate.su_cross e))).ap (Gate.st_ring e)).ap h7).ap (h7.ap (Gate.cad_sweep e))).ap h12
    exact h13
  decide

theorem Gate.or_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Orbit.height) 2670 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.or_flight h3).ap ((Gate.cr_height h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.or_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Orbit.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h23 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h25 := ((Gate.or_height h4).ap h6).ap (((Gate.l_pow h4).ap (Gate.nat 3 h4)).ap h23)
    let h26 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h25
    let h30 := Form.num.map Form.truth
    exact (Form.num.abstract h30 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h26))))
  decide

end
end Harmonics
