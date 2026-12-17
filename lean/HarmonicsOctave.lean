import OctaveHeight

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.lk_factorial {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock Clock)) e (fun _ _ => @Locks.factorial) 550 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h1.here e
    let h8 := h2.with Form.num
    let h9 := h3.under Form.num
    let h10 := Form.num.here h2
    let h20 := ((Gate.l_mul h8).ap (((Gate.l_add h8).ap h10).ap (Gate.nat 1 h8))).ap (h9.ap h10)
    let h23 := ((h3.ap (Gate.nat 0 h2)).test (Gate.nat 1 h2)).and (Form.num.every ((h9.ap (h10.succ)).test h20))
    refine h1.solve h23 ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [Locks.factorial.eq_2,b,← h]; rfl
    rintro rfl
    exact ⟨Locks.factorial.eq_1,Locks.factorial.eq_2⟩
  decide

theorem Gate.oc_variations {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) e (fun _ _ => @Octave.variations) 1350 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h5 := Form.num.map (h3.map h3)
    let h6 := e.with h5
    let h7 := h5.here e
    let h13 := h7.under Form.num
    let h14 := Form.num.here h6
    let h21 := Form.num.every ((h13.ap (h14.succ)).test ((Gate.st_ring (h6.with Form.num)).ap (h13.ap h14)))
    refine h5.solve (((h7.ap (Gate.nat 0 h6)).test (Gate.sp_chorus h6)).and h21) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [Octave.variations.eq_2,b,← h]
    rintro rfl
    exact ⟨Octave.variations.eq_1,Octave.variations.eq_2⟩
  decide

theorem Gate.oc_part {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Octave.part) 1610 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h9 := Gate.cad_flight h1
    let h10 := (((Gate.oc_variations h1).ap (Form.num.here e)).ap ((Gate.sp_chorus h1).ap (Gate.cad_sweep h1))).ap h9
    let h11 := Form.num.map Form.num
    exact (Form.num.abstract (h11.map h11) h10)
  decide

theorem Gate.oc_tune {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Octave.tune) 1740 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h6 := (h1.here e).under Form.num
    let h7 := Form.num.here h2
    let h12 := Form.num.abstract Form.num ((((Gate.oc_part (h2.with Form.num)).ap (h6.ap h7)).ap h6).ap h7)
    exact (h1.abstract h1 h12)
  decide

theorem Gate.oc_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Octave.height) 1870 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.oc_tune h3).ap ((Gate.st_threshold h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.oc_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Octave.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h22 := (Gate.lk_factorial h4).ap (((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4))
    let h23 := ((Gate.oc_height h4).ap h6).ap h22
    let h24 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h23
    let h28 := Form.num.map Form.truth
    exact (Form.num.abstract h28 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h24))))
  decide

end
end Harmonics
