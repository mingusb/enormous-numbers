import HarmonicsWires

namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_volume {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (buses (wires varying varying)) (fixedAt Nat))) e (fun M i => @Etching.Frame.volume M (s M i)) 1800 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := h1.list
    let h3 := h2.map Form.num
    let h4 := e.with (((Form.obj.map Form.obj).list).map Form.num)
    let h5 := h3.here e
    let h10 := h4.with (Form.obj.map Form.obj)
    let h11 := h10.with ((Form.obj.map Form.obj).list)
    let h13 := (h5.under h1).under h2
    let h15 := (h1.here h4).under h2
    let h16 := h2.here h10
    let h36 := h15.ap (((((z.dig).under h3).under h1).under h2).ap (Gate.nat 0 h11))
    let h37 := ((((Gate.l_count z).under h3).under h1).under h2).ap h36
    let h43 := h13.ap ((Gate.l_tail h11 (h1.fix (by decide))).ap h16)
    let h44 := ((Gate.l_mul h11).ap (((Gate.l_pow h11).ap (Gate.nat 2 h11)).ap h37)).ap h43
    let h48 := h1.every (h2.every ((h13.ap (h15.cons h16)).test (((Gate.l_add h11).ap (h13.ap h16)).ap h44)))
    refine h3.solve (((h5.ap (Gate.nil h1 h4)).test (Gate.nat 1 h4)).and h48) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext l
      induction l using Frame.volume.induct with
      | case1 => rw [Frame.volume.eq_1]; exact a.symm
      | case2 x l ih j => rw [Frame.volume.eq_2,b,ih,j];rfl
    rintro rfl
    exact ⟨Frame.volume.eq_1 _,Frame.volume.eq_2 _⟩
  decide

theorem Gate.l_grow {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (buses (wires varying varying)) (buses (wires varying varying)))) e (fun M i => @Etching.Frame.grow M (s M i)) 2300 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.obj
    let h2 := h1.list
    let h3 := e.with ((Form.obj.map Form.obj).list)
    let h4 := h1.fix (by decide)
    let h5 := Gate.l_append h3 h4
    let h6 := h3.with Form.obj
    let h13 := h2.here e
    let h15 := (((Gate.l_volume z).under h2).under Form.obj).ap (h13.under Form.obj)
    let h19 := h5.ap ((Form.obj.abstract Form.obj ((((z.dig).under h2).under Form.obj).ap h15)).cons h13)
    let h20 := h1.map h1
    let h26 := (Gate.l_map (h3.with ((Form.obj.map Form.obj).map (Form.obj.map Form.obj))) h4 h4).ap (h20.here h3)
    let h32 := (Gate.l_single z).under h2
    let h33 := ((Gate.l_flatMap h3 (h20.fix (by decide)) h4).ap (h20.abstract h2 (h26.ap (h13.under h20)))).ap h32
    let h36 := h1.map h20
    let h39 := h3.with ((Form.obj.map Form.obj).map ((Form.obj.map Form.obj).map (Form.obj.map Form.obj)))
    let h47 := (Gate.l_map (h39.with (Form.obj.map Form.obj)) h4 h4).ap (((h36.here h3).under h1).ap (h1.here h39))
    let h48 := h13.under h36
    let h54 := h36.abstract h2 (((Gate.l_flatMap h39 h4 h4).ap (h1.abstract h2 (h47.ap (h48.under h1)))).ap h48)
    let h58 := ((Gate.l_flatMap h3 (h36.fix (by decide)) h4).ap h54).ap ((Gate.l_double z).under h2)
    exact (h2.abstract h2 ((h5.ap (h19.ap h33)).ap h58))
  decide

theorem Gate.l_epoch {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (fixedAt Nat) (buses (wires varying varying)))) e (fun M i => @Etching.Frame.epoch M (s M i)) 2450 := by
  apply Gate.grow
  · let h3 := Form.num.map ((Form.obj.map Form.obj).list)
    let h4 := e.with (Form.num.map ((Form.obj.map Form.obj).list))
    let h5 := h3.here e
    let h11 := h4.with Form.num
    let h12 := h5.under Form.num
    let h13 := Form.num.here h4
    let h21 := (h12.ap (h13.succ)).test ((((Gate.l_grow z).under h3).under Form.num).ap (h12.ap h13))
    let h23 := ((h5.ap (Gate.nat 0 h4)).test ((Gate.l_start z).under h3)).and (Form.num.every h21)
    refine h3.solve h23 ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext n
      induction n with
      | zero => exact a.symm
      | succ n ih => rw [Frame.epoch.eq_2,b,ih]
    rintro rfl
    exact ⟨Frame.epoch.eq_1 _,Frame.epoch.eq_2 _⟩
  decide

theorem Gate.l_tick {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (fixedAt Nat) (fixedAt Nat))) e (fun M i => @Etching.Frame.tick M (s M i)) 2600 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with (Form.num.map Form.num)
    let h3 := h1.here e
    let h4 := Gate.nat 0 h2
    let h7 := h2.with Form.num
    let h8 := h3.under Form.num
    let h9 := Form.num.here h2
    let h19 := (((Gate.l_epoch z).under h1).under Form.num).ap (h8.ap h9)
    let h22 := Form.num.every ((h8.ap (h9.succ)).test ((((Gate.l_volume z).under h1).under Form.num).ap h19))
    refine h1.solve (((h3.ap h4).test h4).and h22) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext n
      induction n with
      | zero => exact a.symm
      | succ n ih => rw [Frame.tick.eq_2,b,ih]
    rintro rfl
    exact ⟨Frame.tick.eq_1 _,Frame.tick.eq_2 _⟩
  decide

end
end Harmonics
