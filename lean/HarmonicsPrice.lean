import CadenceHeight

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_le {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=wires Clock (wires Clock Flag)) e (fun _ _ => Nat.le) 200 := by
  apply Gate.grow
  · let f := e.with Form.num
    let g := f.with Form.num
    let t := ((Gate.l_lt g).ap ((Form.num.here e).under Form.num)).ap (Form.num.here f).succ
    refine (Form.num.abstract (Form.num.map Form.truth) (Form.num.abstract Form.truth t)).congr ?_
    intro M i
    funext a b
    apply propext
    change Nat at a b
    change a < b + 1 ↔ a ≤ b
    omega
  decide

theorem Gate.cad_agrees {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock (fixedAt Bool)) (wires Clock Flag))) e (fun _ _ => @Cadence.agrees) 300 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h7 := Form.num.here h2
    let h9 := h3.with Form.num
    let h11 := h7.under Form.num
    let h13 := Form.num.here h3
    let h17 := ((h1.here e).under Form.num).under Form.num
    let h24 := (((Gate.l_le h9).ap h11).ap h13).imp ((h17.ap (((Gate.l_add h9).ap h13).ap h11)).test (h17.ap h13))
    let h27 := Form.num.abstract Form.truth ((((Gate.l_lt h3).ap (Gate.nat 0 h3)).ap h7).and (Form.num.every h24))
    exact (h1.abstract (Form.num.map Form.truth) h27)
  decide

theorem Gate.cad_returns {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock (fixedAt Bool)) (wires Clock Flag))) e (fun _ _ => @Cadence.returns) 390 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h6 := (h1.here e).under Form.num
    let h8 := Form.num.here h2
    let h10 := h3.with Form.num
    let h14 := Form.num.here h3
    let h19 := ((Gate.l_le h10).ap (h8.under Form.num)).ap h14
    let h21 := Form.num.every ((((Gate.cad_agrees h10).ap (h6.under Form.num)).ap h14).imp h19)
    let h24 := Form.num.map Form.truth
    exact (h1.abstract h24 (Form.num.abstract Form.truth ((((Gate.cad_agrees h3).ap h6).ap h8).and h21)))
  decide

theorem Gate.cad_common {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun _ _ => @Cadence.common) 480 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h6 := Form.num.here h1
    let h8 := h2.with Form.num
    let h12 := Form.num.here h2
    let h27 := ((Gate.l_mul (h8.with Form.num)).ap (h12.under Form.num)).ap (Form.num.here h8)
    let h29 := Form.num.some (((h6.under Form.num).under Form.num).test h27)
    let h30 := (((Gate.l_le h8).ap h12).ap (((Form.num.here e).under Form.num).under Form.num)).imp h29
    let h32 := Form.num.every ((((Gate.l_lt h8).ap (Gate.nat 0 h8)).ap h12).imp h30)
    let h34 := Form.num.abstract Form.truth ((((Gate.l_lt h2).ap (Gate.nat 0 h2)).ap h6).and h32)
    exact (Form.num.abstract (Form.num.map Form.truth) h34)
  decide

theorem Gate.cad_firstCommon {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun _ _ => @Cadence.firstCommon) 570 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h5 := (Form.num.here e).under Form.num
    let h7 := Form.num.here h1
    let h9 := h2.with Form.num
    let h13 := Form.num.here h2
    let h18 := ((Gate.l_le h9).ap (h7.under Form.num)).ap h13
    let h20 := Form.num.every ((((Gate.cad_common h9).ap (h5.under Form.num)).ap h13).imp h18)
    let h23 := Form.num.map Form.truth
    exact (Form.num.abstract h23 (Form.num.abstract Form.truth ((((Gate.cad_common h2).ap h5).ap h7).and h20)))
  decide

theorem Gate.cad_accelerate {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Cadence.accelerate) 310 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := e.with h2
    let h4 := h3.with h1
    let h9 := ((h2.here e).under h1).under Form.num
    let h12 := (h1.here h3).under Form.num
    let h15 := Form.num.here h4
    let h18 := ((((Gate.q_advance (h4.with Form.num)).ap h9).ap h12).ap ((h9.ap h12).ap h15)).ap h15
    exact (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num h18)))
  decide

theorem Gate.cad_shelves {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock Clock) (wires Clock Clock)) (wires Clock (wires (wires Clock Clock) (wires Clock Clock))))) e (fun _ _ => @Cadence.shelves) 490 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h4 := h2.map (Form.num.map h2)
    let h5 := e.with h4
    let h6 := h5.with h2
    let h8 := (h4.here e).under h2
    let h9 := h2.here h5
    let h18 := (h8.under Form.num).ap (h9.under Form.num)
    let h19 := Form.num.here h6
    let h26 := Form.num.every ((h18.ap (h19.succ)).test ((Gate.cad_accelerate (h6.with Form.num)).ap (h18.ap h19)))
    refine h4.solve ((h2.every (((h8.ap h9).ap (Gate.nat 0 h6)).test h9)).and (h2.every h26)) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u k
      induction k with
      | zero => exact (a u).symm
      | succ k h => rw [Cadence.shelves.eq_2,b,← h]
    rintro rfl
    exact ⟨Cadence.shelves.eq_1,Cadence.shelves.eq_2⟩
  decide

theorem Gate.cad_sweep {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Cadence.sweep) 580 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := e.with h2
    let h4 := h3.with h1
    let h12 := (h1.here h3).under Form.num
    let h13 := Form.num.here h4
    let h15 := ((Gate.cad_shelves (h4.with Form.num)).ap (((h2.here e).under h1).under Form.num)).ap (h12.ap h13)
    exact (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num ((h15.ap h12).ap h13))))
  decide

theorem Gate.cad_flight {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Cadence.flight) 670 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := Gate.cad_sweep h2
    exact (h1.abstract h1 ((h3.ap (h3.ap (Gate.q_second h2))).ap (h1.here e)))
  decide

theorem Gate.cad_heightAt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Cadence.heightAt) 760 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.cad_flight h3).ap ((Gate.q_height h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.cad_testAt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock (fixedAt Bool)) (wires Clock (wires Clock Flag)))) e (fun Y _ => @Cadence.testAt Y) 3150 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h4 := h3.with Form.num
    let h5 := Form.num.map Form.num
    let h6 := h4.with h5
    let h8 := h5.here h4
    let h10 := h6.with Form.num
    let h11 := h10.with Form.num
    let h18 := (((((h1.here e).under Form.num).under Form.num).under h5).under Form.num).under Form.num
    let h21 := (Form.num.here h6).under Form.num
    let h25 := Form.num.here h10
    let h32 := Gate.l_add h11
    let h35 := ((Gate.cad_heightAt h11).ap ((h8.under Form.num).under Form.num)).ap ((h32.ap h21).ap h25)
    let h46 := (((Form.num.here h3).under h5).under Form.num).under Form.num
    let h47 := (h32.ap (((((Form.num.here h2).under Form.num).under h5).under Form.num).under Form.num)).ap h46
    let h49 := (((Gate.cad_firstCommon h11).ap h21).ap h25).and (((Gate.l_le h11).ap h35).ap h47)
    let h52 := Form.num.some (Form.num.some ((((Gate.cad_returns h11).ap h18).ap h21).and h49))
    let h56 := Form.num.map Form.truth
    let h57 := Form.num.abstract h56 (Form.num.abstract Form.truth (h5.some (((Gate.l_traceOf h6).ap h8).and h52)))
    exact (h1.abstract (Form.num.map h56) h57)
  decide

end
end Harmonics
