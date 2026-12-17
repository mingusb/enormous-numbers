import ChimeDelay

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_twice {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.twice) 50 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h5.ap (Form.num.here h2)))))
  decide

theorem Gate.q_run {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock (wires Clock Clock)))) e (fun _ _ => @Chime.run) 160 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h3 := h1.map (Form.num.map h1)
    let h4 := e.with h3
    let h5 := h4.with h1
    let h6 := h5.with Form.num
    let h9 := ((h3.here e).under h1).under Form.num
    let h11 := (h1.here h4).under Form.num
    let h13 := Form.num.here h5
    let h20 := h6.with Form.num
    let h22 := h11.under Form.num
    let h25 := ((h9.under Form.num).ap h22).ap (h13.under Form.num)
    let h26 := Form.num.here h6
    let h34 := h1.every (Form.num.every (Form.num.every ((h25.ap (h26.succ)).test (h22.ap (h25.ap h26)))))
    refine h3.solve ((h1.every (Form.num.every ((((h9.ap h11).ap h13).ap (Gate.nat 0 h6)).test h13))).and h34) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Chime.run.eq_2,b,← h]
    rintro rfl
    exact ⟨Chime.run.eq_1,Chime.run.eq_2⟩
  decide

theorem Gate.q_advance {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock (wires Clock Clock))))) e (fun _ _ => @Chime.advance) 190 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h5 := h2.map (h1.map (Form.num.map h1))
    let h6 := e.with h5
    let h7 := h6.with h2
    let h8 := h7.with h1
    let h11 := ((h5.here e).under h2).under h1
    let h13 := (h2.here h6).under h1
    let h15 := h1.here h7
    let h22 := h8.with Form.num
    let h24 := h13.under Form.num
    let h27 := ((h11.under Form.num).ap h24).ap (h15.under Form.num)
    let h28 := Form.num.here h8
    let h36 := h2.every (h1.every (Form.num.every ((h27.ap (h28.succ)).test (h24.ap (h27.ap h28)))))
    refine h5.solve ((h2.every (h1.every ((((h11.ap h13).ap h15).ap (Gate.nat 0 h8)).test h15))).and h36) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Chime.advance.eq_2,b,← h]
    rintro rfl
    exact ⟨Chime.advance.eq_1,Chime.advance.eq_2⟩
  decide

theorem Gate.q_promote {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.promote) 235 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h6 := (h1.here e).under Form.num
    let h8 := Form.num.here h2
    let h12 := Form.num.abstract Form.num ((((Gate.q_run (h2.with Form.num)).ap h6).ap h8).ap (h6.ap h8))
    exact (h1.abstract h1 h12)
  decide

theorem Gate.q_first {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.first) 305 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h8 := (h1.here e).under Form.num
    let h10 := Form.num.here h2
    let h13 := ((((Gate.q_advance h3).ap (Gate.q_promote h3)).ap h8).ap (h8.ap h10)).ap h10
    exact (h1.abstract h1 (Form.num.abstract Form.num h13))
  decide

theorem Gate.q_second {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.second) 375 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := Gate.q_first h3
    let h8 := (h1.here e).under Form.num
    let h11 := Form.num.here h2
    let h15 := Form.num.abstract Form.num (((((Gate.q_advance h3).ap h5).ap h8).ap ((h5.ap h8).ap h11)).ap h11)
    exact (h1.abstract h1 h15)
  decide

theorem Gate.q_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Chime.height) 445 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h14 := Gate.nat 2 h3
    let h15 := ((Gate.l_add h3).ap (((Gate.q_second h3).ap ((Gate.q_twice h3).ap h5)).ap (Form.num.here h2))).ap h14
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap h15)))
  decide

theorem Gate.q_tone {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock Flag)) e (fun Y _ => @Chime.tone Y) 2900 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := Form.num.map Form.num
    let h3 := h1.with h2
    let h5 := h2.here h1
    let h13 := ((Form.num.here e).under h2).test (((Gate.q_height h3).ap h5).ap (Gate.thirdSize h3))
    exact (Form.num.abstract Form.truth (h2.some (((Gate.l_traceOf h3).ap h5).and h13)))
  decide

theorem Gate.q_rhythm {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock Flag)) e (fun Y _ => @Chime.rhythm Y) 2900 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := Form.num.map Form.num
    let h3 := h1.with h2
    let h5 := h2.here h1
    let h7 := h3.with Form.num
    let h17 := (Gate.l_add h7).ap (((Gate.q_height h7).ap (h5.under Form.num)).ap (Gate.thirdSize h7))
    let h24 := h17.ap (((Gate.l_mul h7).ap (h17.ap (Gate.nat 1 h7))).ap (Form.num.here h3))
    let h26 := Form.num.some ((((Form.num.here e).under h2).under Form.num).test h24)
    exact (Form.num.abstract Form.truth (h2.some (((Gate.l_traceOf h3).ap h5).and h26)))
  decide

end
end Harmonics
