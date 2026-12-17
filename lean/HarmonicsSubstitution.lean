import SubstitutionDepth

namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.su_recur {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires Clock (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))))) e (fun _ _ => @Substitution.recur) 420 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h8 := h5.map (h4.map (Form.num.map h4))
    let h9 := e.with h8
    let h10 := h9.with h5
    let h11 := h10.with h4
    let h14 := ((h8.here e).under h5).under h4
    let h16 := (h5.here h9).under h4
    let h18 := h4.here h10
    let h25 := h11.with Form.num
    let h27 := h16.under Form.num
    let h30 := ((h14.under Form.num).ap h27).ap (h18.under Form.num)
    let h31 := Form.num.here h11
    let h39 := h5.every (h4.every (Form.num.every ((h30.ap (h31.succ)).test (h27.ap (h30.ap h31)))))
    refine h8.solve ((h5.every (h4.every ((((h14.ap h16).ap h18).ap (Gate.nat 0 h11)).test h18))).and h39) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Substitution.recur.eq_2,b,← h]
    rintro rfl
    exact ⟨Substitution.recur.eq_1,Substitution.recur.eq_2⟩
  decide

theorem Gate.su_cross {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))) e (fun _ _ => @Substitution.cross) 1450 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h6 := e.with h5
    let h7 := h6.with h4
    let h8 := h7.with h3
    let h9 := h8.with h2
    let h10 := h9.with h1
    let h18 := (((((h5.here e).under h4).under h3).under h2).under h1).under Form.num
    let h24 := ((((h4.here h6).under h3).under h2).under h1).under Form.num
    let h27 := (h1.here h9).under Form.num
    let h28 := Form.num.here h10
    let h34 := (((h3.here h7).under h2).under h1).under Form.num
    let h38 := ((h2.here h8).under h1).under Form.num
    let h40 := ((((((Gate.su_recur (h10.with Form.num)).ap h18).ap h24).ap (h27.ap h28)).ap h34).ap h38).ap h27
    let h45 := h3.abstract h3 (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num (h40.ap h28))))
    exact (h5.abstract h5 (h4.abstract h4 h45))
  decide

theorem Gate.su_stepUp {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Substitution.stepUp) 1730 := by
  apply Gate.grow
  · let h1 := Gate.su_cross e
    let h5 := Gate.sp_chorus e
    exact ((((h1.ap (h1.ap (Gate.st_ring e))).ap h5).ap (h5.ap (Gate.cad_sweep e))).ap (Gate.cad_flight e))
  decide

theorem Gate.su_liftAt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Substitution.liftAt) 2010 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.su_stepUp h3).ap ((Gate.oc_height h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.su_passage {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Substitution.passage Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h21 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h24 := ((Gate.su_liftAt h4).ap h6).ap (((Gate.l_mul h4).ap h21).ap h21)
    let h25 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h24
    let h29 := Form.num.map Form.truth
    exact (Form.num.abstract h29 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h25))))
  decide

end
end Harmonics
