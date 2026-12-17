import HarmonicsDynamics

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_vary {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.vary) 630 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h3 := (Form.num.list).pair Form.point
    let h4 := h3.list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h11 := h10.with h4
    let h17 := (((Form.space.here h8).under h1).under h4).under h3
    let h19 := h3.here h11
    let h29 := ((h1.here h9).under h4).under h3
    let h33 := h19.cons ((h4.here h10).under h3)
    let h34 := (((((((h7.here e).under Form.space).under h1).under h4).under h3).ap h17).ap h29).ap h33
    let h37 := h4.abstract Form.truth (h3.some ((((Gate.q_admissible (h11.with h3)).ap h17).ap h19).and h34))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 h37)))
  decide

theorem Gate.q_remove {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.remove) 655 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h3 := (Form.num.list).pair Form.point
    let h4 := h3.list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h19 := ((((h7.here e).under Form.space).under h1).under h4).ap (((Form.space.here h8).under h1).under h4)
    let h27 := (h19.ap ((h1.here h9).under h4)).ap ((Gate.l_tail (h10.with h4) (h3.fix (by decide))).ap (h4.here h10))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 (h4.abstract Form.truth h27))))
  decide

theorem Gate.q_bypass {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.bypass) 680 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h4 := ((Form.num.list).pair Form.point).list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h19 := ((((h7.here e).under Form.space).under h1).under h4).ap (((Form.space.here h8).under h1).under h4)
    let h26 := (h19.ap ((h1.here h9).under h4)).ap ((Gate.q_loseOne (h10.with h4)).ap (h4.here h10))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 (h4.abstract Form.truth h26))))
  decide

theorem Gate.q_reverseTwo {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.reverseTwo) 705 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h4 := ((Form.num.list).pair Form.point).list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h19 := ((((h7.here e).under Form.space).under h1).under h4).ap (((Form.space.here h8).under h1).under h4)
    let h26 := (h19.ap ((h1.here h9).under h4)).ap ((Gate.q_flip (h10.with h4)).ap (h4.here h10))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 (h4.abstract Form.truth h26))))
  decide

theorem Gate.q_turn {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))))) e (fun _ _ => @FlatTables.turn) 730 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h4 := ((Form.num.list).pair Form.point).list
    let h5 := h4.map Form.truth
    let h6 := h1.map h5
    let h7 := Form.space.map h6
    let h8 := e.with h7
    let h9 := h8.with Form.space
    let h10 := h9.with h1
    let h19 := ((((h7.here e).under Form.space).under h1).under h4).ap (((Form.space.here h8).under h1).under h4)
    let h26 := (h19.ap ((h1.here h9).under h4)).ap ((Gate.q_cycle (h10.with h4)).ap (h4.here h10))
    exact (h7.abstract h7 (Form.space.abstract h6 (h1.abstract h5 (h4.abstract Form.truth h26))))
  decide

theorem Gate.q_changes {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(buses (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag)))))) e (fun _ _ => @FlatTables.changes) 760 := by
  apply Gate.grow
  · let h12 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h17 := (Gate.q_bypass e).cons ((Gate.q_reverseTwo e).cons ((Gate.q_turn e).cons (Gate.nil (h12.map h12) e)))
    exact ((Gate.q_vary e).cons ((Gate.q_remove e).cons h17))
  decide

theorem Gate.q_update {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag) (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag)))) e (fun _ _ => @FlatTables.update) 990 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h8 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h9 := h8.map Form.truth
    let h10 := h1.with h9
    let h11 := h10.with h8
    let h19 := h8.here h10
    let h20 := ((Gate.q_typing h11).ap ((Gate.q_stages h11).ap (((Form.num.here e).under h9).under h8))).ap h19
    let h22 := (h9.here h1).under h8
    let h24 := h8.map h8
    let h25 := h11.with h24
    let h30 := h24.here h11
    let h32 := h25.with h8
    let h35 := h8.here h25
    let h42 := (((h22.under h24).under h8).ap h35).and (((h19.under h24).under h8).test ((h30.under h8).ap h35))
    let h44 := (((Gate.l_member h25 (h24.fix (by decide))).ap (Gate.q_changes h25)).ap h30).and (h8.some h42)
    let h49 := h9.abstract h9 (h8.abstract Form.truth (h20.or ((h22.ap h19).or (h24.some h44))))
    exact (Form.num.abstract (h9.map h9) h49)
  decide

theorem Gate.q_layers {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (fixedAt (Type 2)) (wires (wires Clock (fixedAt Bool)) (wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) Flag))) Flag))) e (fun _ _ => @FlatTables.layers) 1160 := by
  apply Gate.grow
  · let h7 := Form.space.map ((Form.num.map Form.bit).map ((((Form.num.list).pair Form.point).list).map Form.truth))
    let h9 := Form.num.map (h7.map Form.truth)
    let h10 := e.with h9
    let h11 := h9.here e
    let h18 := h10.with Form.num
    let h19 := h11.under Form.num
    let h20 := Form.num.here h10
    let h31 := ((Gate.q_update h18).ap (((Gate.l_add h18).ap h20).ap (Gate.nat 1 h18))).ap (h19.ap h20)
    let h34 := Form.num.every ((h19.ap (h20.succ)).test ((Gate.q_coarse h18).ap h31))
    refine h9.solve (((h11.ap (Gate.nat 0 h10)).test ((Gate.q_coarse h10).ap (Gate.q_beginWith h10))).and h34) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [FlatTables.layers.eq_2,b,← h]
    rintro rfl
    exact ⟨FlatTables.layers.eq_1,FlatTables.layers.eq_2⟩
  decide

theorem Gate.q_selected {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock (fixedAt Bool)) Flag) Flag)) e (fun _ _ => @FlatTables.selected) 1220 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := h1.map Form.truth
    let h3 := e.with h2
    let h5 := (Form.num.list).pair Form.point
    let h9 := Form.space.map (h1.map ((h5.list).map Form.truth))
    let h10 := h3.with h9
    let h18 := h9.here h3
    let h22 := h10.with h1
    let h30 := (((h18.under h1).under Form.space).ap (Form.space.here h22)).ap ((h1.here h10).under Form.space)
    let h34 := h1.abstract Form.truth (Form.space.some (h30.ap (Gate.nil h5 (h22.with Form.space))))
    let h35 := ((h2.here e).under h9).test h34
    let h36 := (((Gate.q_layers h10).ap (((Gate.l_pow h10).ap (Gate.nat 2 h10)).ap (Gate.nat 17 h10))).ap h18).and h35
    exact (h2.abstract Form.truth (h9.some h36))
  decide

end
end Harmonics
