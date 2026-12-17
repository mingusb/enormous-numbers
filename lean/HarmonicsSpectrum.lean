import SpectrumStages

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.sp_stages {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires Clock (wires (wires Clock Clock) (wires Clock Clock)))))) e (fun _ _ => @Spectrum.stages) 300 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h6 := h3.map (h2.map (Form.num.map h2))
    let h7 := e.with h6
    let h8 := h7.with h3
    let h9 := h8.with h2
    let h12 := ((h6.here e).under h3).under h2
    let h14 := (h3.here h7).under h2
    let h16 := h2.here h8
    let h23 := h9.with Form.num
    let h25 := h14.under Form.num
    let h28 := ((h12.under Form.num).ap h25).ap (h16.under Form.num)
    let h29 := Form.num.here h9
    let h37 := h3.every (h2.every (Form.num.every ((h28.ap (h29.succ)).test (h25.ap (h28.ap h29)))))
    refine h6.solve ((h3.every (h2.every ((((h12.ap h14).ap h16).ap (Gate.nat 0 h9)).test h16))).and h37) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Spectrum.stages.eq_2,b,← h]
    rintro rfl
    exact ⟨Spectrum.stages.eq_1,Spectrum.stages.eq_2⟩
  decide

theorem Gate.sp_chorus {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) e (fun _ _ => @Spectrum.chorus) 830 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := e.with h3
    let h5 := h4.with h2
    let h6 := h5.with h1
    let h16 := ((h2.here h4).under h1).under Form.num
    let h17 := ((Gate.sp_stages (h6.with Form.num)).ap ((((h3.here e).under h2).under h1).under Form.num)).ap h16
    let h19 := (h1.here h5).under Form.num
    let h20 := Form.num.here h6
    let h27 := h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num (((h17.ap (h19.ap h20)).ap h19).ap h20)))
    exact (h3.abstract h3 h27)
  decide

theorem Gate.sp_tide {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Spectrum.tide) 930 := by
  apply Gate.grow
  · let h1 := Gate.sp_chorus e
    exact ((h1.ap (h1.ap (Gate.cad_sweep e))).ap (Gate.cad_flight e))
  decide

theorem Gate.sp_roof {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Spectrum.roof) 1030 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.sp_tide h3).ap ((Gate.cad_heightAt h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.sp_below {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Spectrum.below Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h21 := ((Gate.sp_roof h4).ap h6).ap (((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4))
    let h22 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h21
    let h26 := Form.num.map Form.truth
    exact (Form.num.abstract h26 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h22))))
  decide

end
end Harmonics
