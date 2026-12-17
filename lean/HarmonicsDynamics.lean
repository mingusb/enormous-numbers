import HarmonicsAtoms

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.q_stages {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (buses (buses Clock)))) e (fun _ _ => @FlatTables.stages) 840 := by
  apply Gate.grow
  · let h1 := Form.num.list
    let h2 := h1.list
    let h3 := Form.num.map h2
    let h4 := e.with h3
    let h5 := h3.here e
    let h10 := h4.with Form.num
    let h11 := h5.under Form.num
    let h12 := Form.num.here h4
    let h15 := h1.fix (by decide)
    let h16 := Gate.l_append h10 h15
    let h17 := h11.ap h12
    let h26 := h10.with h1
    let h35 := ((Gate.l_map h26 h15 h15).ap ((Gate.q_hom h26).ap (h1.here h10))).ap ((h11.under h1).ap (h12.under h1))
    let h38 := ((Gate.l_flatMap h10 h15 h15).ap (h1.abstract h2 h35)).ap h17
    let h39 := (h16.ap ((h16.ap h17).ap (((Gate.l_map h10 h15 h15).ap (Gate.q_many h10)).ap h17))).ap h38
    let h42 := ((h5.ap (Gate.nat 0 h4)).test (Gate.q_initial h4)).and (Form.num.every ((h11.ap (h12.succ)).test h39))
    refine h3.solve h42 ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [FlatTables.stages.eq_2,b,← h]; rfl
    rintro rfl
    exact ⟨FlatTables.stages.eq_1,FlatTables.stages.eq_2⟩
  decide

theorem Gate.q_loseOne {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) (buses (bundle (buses Clock) (fixedAt Point.{2}))))) e (fun _ _ => @FlatTables.loseOne) 410 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h3 := h2.list
    let h4 := h3.map h3
    let h5 := e.with h4
    let h6 := h4.here e
    let h7 := Gate.nil h2 h5
    let h10 := h5.with h2
    let h15 := (h2.here h5).under h3
    let h16 := h3.here h10
    let h22 := h15.cons ((Gate.l_tail (h10.with h3) (h2.fix (by decide))).ap h16)
    let h26 := ((h6.ap h7).test h7).and (h2.every (h3.every ((((h6.under h2).under h3).ap (h15.cons h16)).test h22)))
    refine h4.solve h26 ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      match k with
      | [] => exact (a).symm
      | x::t => exact (b x t).symm
    rintro rfl
    exact ⟨FlatTables.loseOne.eq_1,FlatTables.loseOne.eq_2⟩
  decide

theorem Gate.q_flip {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) (buses (bundle (buses Clock) (fixedAt Point.{2}))))) e (fun _ _ => @FlatTables.flip) 210 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h3 := h2.list
    let h4 := h3.map h3
    let h5 := e.with h4
    let h6 := h4.here e
    let h7 := Gate.nil h2 h5
    let h10 := h5.with h2
    let h11 := h6.under h2
    let h12 := h2.here h5
    let h14 := h12.cons (Gate.nil h2 h10)
    let h18 := h10.with h2
    let h19 := h18.with h3
    let h23 := (h12.under h2).under h3
    let h25 := (h2.here h10).under h3
    let h26 := h3.here h18
    let h33 := h3.every ((((h11.under h2).under h3).ap (h23.cons (h25.cons h26))).test (h25.cons (h23.cons h26)))
    let h37 := ((h6.ap h7).test h7).and ((h2.every ((h11.ap h14).test h14)).and (h2.every (h2.every h33)))
    refine h4.solve h37 ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b,c⟩
      funext k
      match k with
      | [] => exact (a).symm
      | [x] => exact (b x).symm
      | x::y::t => exact (c x y t).symm
    rintro rfl
    exact ⟨FlatTables.flip.eq_1,FlatTables.flip.eq_2,FlatTables.flip.eq_3⟩
  decide

theorem Gate.q_cycle {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (buses (bundle (buses Clock) (fixedAt Point.{2}))) (buses (bundle (buses Clock) (fixedAt Point.{2}))))) e (fun _ _ => @FlatTables.cycle) 240 := by
  apply Gate.grow
  · let h2 := (Form.num.list).pair Form.point
    let h3 := h2.list
    let h4 := h3.map h3
    let h5 := e.with h4
    let h6 := h4.here e
    let h7 := Gate.nil h2 h5
    let h10 := h5.with h2
    let h11 := h6.under h2
    let h12 := h2.here h5
    let h14 := h12.cons (Gate.nil h2 h10)
    let h18 := h10.with h2
    let h19 := h11.under h2
    let h20 := h12.under h2
    let h21 := h2.here h10
    let h24 := h20.cons (h21.cons (Gate.nil h2 h18))
    let h29 := h18.with h2
    let h30 := h29.with h3
    let h34 := (h20.under h2).under h3
    let h36 := (h21.under h2).under h3
    let h38 := (h2.here h18).under h3
    let h39 := h3.here h29
    let h46 := h36.cons (h38.cons (h34.cons h39))
    let h49 := h2.every (h3.every ((((h19.under h2).under h3).ap (h34.cons (h36.cons (h38.cons h39)))).test h46))
    let h52 := (h2.every (h2.every ((h19.ap h24).test h24))).and (h2.every (h2.every h49))
    refine h4.solve (((h6.ap h7).test h7).and ((h2.every ((h11.ap h14).test h14)).and h52)) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b,c,d⟩
      funext k
      match k with
      | [] => exact (a).symm
      | [x] => exact (b x).symm
      | [x,y] => exact (c x y).symm
      | x::y::z::t => exact (d x y z t).symm
    rintro rfl
    exact ⟨FlatTables.cycle.eq_1,FlatTables.cycle.eq_2,FlatTables.cycle.eq_3,FlatTables.cycle.eq_4⟩
  decide

end
end Harmonics
