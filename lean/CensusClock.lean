import CensusWires

namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_volume {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (series (arrows points points)) (constant Nat))) e (fun M i => @Etching.Frame.volume M (s M i)) 1500 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := h1.list
    let h3 := h2.arrow Domain.num
    let h4 := e.with (arrows (series (arrows points points)) (constant Nat))
    let h5 := h3.last e
    let h10 := h4.with (arrows points points)
    let h11 := h10.with (series (arrows points points))
    let h13 := (h5.under h1).under h2
    let h15 := (h1.last h4).under h2
    let h16 := h2.last h10
    let h36 := h15.ap (((((z.dig).under h3).under h1).under h2).ap (Visible.nat 0 h11))
    let h37 := ((((Visible.l_count z).under h3).under h1).under h2).ap h36
    let h43 := h13.ap ((Visible.l_tail h11 (h1.fix (by decide))).ap h16)
    let h44 := ((Visible.l_mul h11).ap (((Visible.l_pow h11).ap (Visible.nat 2 h11)).ap h37)).ap h43
    let h48 := h1.every (h2.every ((h13.ap (h15.cons h16)).test (((Visible.l_add h11).ap (h13.ap h16)).ap h44)))
    refine h3.solve (((h5.ap (Visible.nil h1 h4)).test (Visible.nat 1 h4)).and h48) ?_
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

theorem Visible.l_grow {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (series (arrows points points)) (series (arrows points points)))) e (fun M i => @Etching.Frame.grow M (s M i)) 2000 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := h1.list
    let h3 := e.with (series (arrows points points))
    let h4 := h1.fix (by decide)
    let h5 := Visible.l_append h3 h4
    let h6 := h3.with points
    let h13 := h2.last e
    let h15 := (((Visible.l_volume z).under h2).under Domain.obj).ap (h13.under Domain.obj)
    let h19 := h5.ap ((Domain.obj.abstract Domain.obj ((((z.dig).under h2).under Domain.obj).ap h15)).cons h13)
    let h20 := h1.arrow h1
    let h26 := (Visible.l_map (h3.with (arrows (arrows points points) (arrows points points))) h4 h4).ap (h20.last h3)
    let h32 := (Visible.l_single z).under h2
    let h33 := ((Visible.l_flatMap h3 (h20.fix (by decide)) h4).ap (h20.abstract h2 (h26.ap (h13.under h20)))).ap h32
    let h36 := h1.arrow h20
    let h39 := h3.with (arrows (arrows points points) (arrows (arrows points points) (arrows points points)))
    let h47 := (Visible.l_map (h39.with (arrows points points)) h4 h4).ap (((h36.last h3).under h1).ap (h1.last h39))
    let h48 := h13.under h36
    let h54 := h36.abstract h2 (((Visible.l_flatMap h39 h4 h4).ap (h1.abstract h2 (h47.ap (h48.under h1)))).ap h48)
    let h58 := ((Visible.l_flatMap h3 (h36.fix (by decide)) h4).ap h54).ap ((Visible.l_double z).under h2)
    exact (h2.abstract h2 ((h5.ap (h19.ap h33)).ap h58))
  decide

theorem Visible.l_epoch {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (constant Nat) (series (arrows points points)))) e (fun M i => @Etching.Frame.epoch M (s M i)) 2150 := by
  apply Visible.grow
  · let h3 := Domain.num.arrow ((Domain.obj.arrow Domain.obj).list)
    let h4 := e.with (arrows (constant Nat) (series (arrows points points)))
    let h5 := h3.last e
    let h11 := h4.with (constant Nat)
    let h12 := h5.under Domain.num
    let h13 := Domain.num.last h4
    let h21 := (h12.ap (h13.succ)).test ((((Visible.l_grow z).under h3).under Domain.num).ap (h12.ap h13))
    let h23 := ((h5.ap (Visible.nat 0 h4)).test ((Visible.l_start z).under h3)).and (Domain.num.every h21)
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

theorem Visible.l_tick {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (constant Nat) (constant Nat))) e (fun M i => @Etching.Frame.tick M (s M i)) 2300 := by
  apply Visible.grow
  · let h1 := Domain.num.arrow Domain.num
    let h2 := e.with (arrows (constant Nat) (constant Nat))
    let h3 := h1.last e
    let h4 := Visible.nat 0 h2
    let h7 := h2.with (constant Nat)
    let h8 := h3.under Domain.num
    let h9 := Domain.num.last h2
    let h19 := (((Visible.l_epoch z).under h1).under Domain.num).ap (h8.ap h9)
    let h22 := Domain.num.every ((h8.ap (h9.succ)).test ((((Visible.l_volume z).under h1).under Domain.num).ap h19))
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

theorem Visible.l_focus {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(constant Nat)) e (fun M i => @Etching.focus M (s M i)) 2400 := by
  apply Visible.grow
  · let h1 := Visible.l_tick z
    exact (h1.ap (h1.ap (h1.ap (Visible.nat 64 e))))
  decide

theorem Visible.l_reaches {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (constant Prop))) e (fun M _ => @Etching.reaches M) 2550 := by
  apply Visible.grow
  · let h1 := e.with (constant Nat)
    let h2 := Domain.num.arrow Domain.obj
    let h3 := h1.with (arrows (constant Nat) points)
    let h4 := Domain.fam.arrow Domain.obj
    let h5 := h3.with (arrows (constant Type) points)
    let h6 := Domain.element.arrow Domain.obj
    let h7 := h5.with (arrows (constant Element) points)
    let h9 := Domain.obj.arrow (Domain.obj.arrow Domain.obj)
    let h10 := h7.with (arrows points (arrows points points))
    let h12 := (Domain.obj.arrow Domain.truth).arrow Domain.obj
    let h13 := h10.with (arrows (arrows points (constant Prop)) points)
    let h19 := ((((h2.last h1).under h4).under h6).under h9).under h12
    let h24 := (((h4.last h3).under h6).under h9).under h12
    let h28 := ((h6.last h5).under h9).under h12
    let h31 := (h9.last h7).under h12
    let h33 := h12.last h10
    let h54 := (((((Domain.num.last e).under h2).under h4).under h6).under h9).under h12
    let h55 := (Visible.l_focus (Coordinates.pack h19 h24 h28 h31 h33 (by decide))).test h54
    let h56 := ((((((Visible.l_generated h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h55
    let h57 := ((((((Visible.l_separated h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h56
    let h60 := h9.some (h12.some (((((((Visible.l_grades h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h57))
    exact (Domain.num.abstract Domain.truth (h2.some (h4.some (h6.some h60))))
  decide

end
end Census
