import CensusArithmetic

namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_singleOr {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) :
    Visible (F:=(arrows F (arrows (arrows F (constant Prop)) F))) e (fun M _ => @Frame.singleOr (F M)) 110 := by
  apply Visible.grow
  · let h1 := zF.arrow Domain.truth
    let h3 := zF.arrow (h1.arrow zF)
    let h4 := e.with (arrows F (arrows (arrows F (constant Prop)) F))
    let h5 := h4.with F
    let h6 := h5.with (arrows F (constant Prop))
    let h7 := h6.with F
    let h8 := h1.last h5
    let h9 := h8.under zF
    let h10 := zF.last h6
    let h12 := h7.with F
    let h14 := zF.last h7
    let h20 := (h9.ap h10).and (zF.every (((h9.under zF).ap h14).imp ((h10.under zF).test h14)))
    let h23 := ((h3.last e).under zF).under h1
    let h26 := (zF.last h4).under h1
    let h38 := ((zF.some h20).neg).imp (((h23.ap h26).ap h8).test h26)
    let h40 := h1.every ((zF.every (h20.imp ((((h23.under zF).ap (h26.under zF)).ap h9).test h10))).and h38)
    refine h3.solve (zF.every h40) ?_
    intro M i f
    dsimp only
    constructor
    · intro h
      funext z P
      rw [Frame.singleOr]
      split
      · rename_i p
        exact ((h z P).1 _ (choose_spec p)).symm
      rename_i p
      exact ((h z P).2 p).symm
    rintro rfl z P
    constructor
    · rintro x ⟨a,t⟩
      have w : ∃ x, P x ∧ ∀ y, P y → x = y := ⟨x,a,t⟩
      rw [Frame.singleOr,dite_eq_left w]
      exact (choose_spec w).2 _ a
    intro h
    rw [Frame.singleOr,dite_eq_right h]
  decide

theorem Visible.l_select {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points (constant Prop)) points)) e (fun M i => @Etching.Frame.select M (s M i)) 250 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.truth
    let h2 := e.with (arrows points (constant Prop))
    let h9 := (Visible.l_singleOr h2 (Domain.obj.fix (by decide))).ap (((z.dig).under h1).ap (Visible.nat 0 h2))
    exact (h1.abstract Domain.obj (h9.ap (h1.last e)))
  decide

theorem Visible.l_count {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points (constant Nat))) e (fun M i => @Etching.Frame.count M (s M i)) 335 := by
  apply Visible.grow
  · let h1 := e.with points
    let h6 := h1.with (constant Nat)
    let h13 := (Domain.obj.last e).under Domain.num
    let h14 := ((((z.dig).under Domain.obj).under Domain.num).ap (Domain.num.last h1)).test h13
    let h15 := Domain.num.abstract Domain.truth h14
    let h16 := ((Visible.l_singleOr h1 (Domain.num.fix (by decide))).ap (Visible.nat 0 h1)).ap h15
    exact (Domain.obj.abstract Domain.num h16)
  decide

theorem Visible.l_contains {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points (arrows points (constant Prop)))) e (fun M i => @Etching.Frame.contains M (s M i)) 420 := by
  apply Visible.grow
  · let h1 := e.with points
    let h2 := h1.with points
    let h3 := Domain.obj.arrow Domain.truth
    let h6 := h3.last h2
    let h15 := ((((z.set).under Domain.obj).under Domain.obj).under h3).ap h6
    let h19 := h6.ap ((Domain.obj.last h1).under h3)
    let h20 := ((((Domain.obj.last e).under Domain.obj).under h3).test h15).and h19
    let h22 := h3.some (((Visible.l_narrow (h2.with (arrows points (constant Prop)))).ap h6).and h20)
    exact (Domain.obj.abstract h3 (Domain.obj.abstract Domain.truth h22))
  decide

theorem Visible.l_fst {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points points)) e (fun M i => @Etching.Frame.fst M (s M i)) 505 := by
  apply Visible.grow
  · let h1 := e.with points
    let h4 := h1.with points
    let h5 := h4.with points
    let h14 := (Domain.obj.last h1).under Domain.obj
    let h17 := (((((z.join).under Domain.obj).under Domain.obj).under Domain.obj).ap h14).ap (Domain.obj.last h4)
    let h19 := Domain.obj.some ((((Domain.obj.last e).under Domain.obj).under Domain.obj).test h17)
    let h21 := ((Visible.l_select z).under Domain.obj).ap (Domain.obj.abstract Domain.truth h19)
    exact (Domain.obj.abstract Domain.obj h21)
  decide

theorem Visible.l_snd {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points points)) e (fun M i => @Etching.Frame.snd M (s M i)) 590 := by
  apply Visible.grow
  · let h1 := e.with points
    let h4 := h1.with points
    let h5 := h4.with points
    let h16 := (Domain.obj.last h1).under Domain.obj
    let h17 := (((((z.join).under Domain.obj).under Domain.obj).under Domain.obj).ap (Domain.obj.last h4)).ap h16
    let h19 := Domain.obj.some ((((Domain.obj.last e).under Domain.obj).under Domain.obj).test h17)
    let h21 := ((Visible.l_select z).under Domain.obj).ap (Domain.obj.abstract Domain.truth h19)
    exact (Domain.obj.abstract Domain.obj h21)
  decide

theorem Visible.l_read {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points (arrows points points))) e (fun M i => @Etching.Frame.read M (s M i)) 675 := by
  apply Visible.grow
  · let h1 := e.with points
    let h2 := h1.with points
    let h6 := h2.with points
    let h13 := ((Domain.obj.last e).under Domain.obj).under Domain.obj
    let h20 := (Domain.obj.last h1).under Domain.obj
    let h23 := (((((z.join).under Domain.obj).under Domain.obj).under Domain.obj).ap h20).ap (Domain.obj.last h2)
    let h24 := (((((Visible.l_contains z).under Domain.obj).under Domain.obj).under Domain.obj).ap h13).ap h23
    let h26 := (((Visible.l_select z).under Domain.obj).under Domain.obj).ap (Domain.obj.abstract Domain.truth h24)
    exact (Domain.obj.abstract (Domain.obj.arrow Domain.obj) (Domain.obj.abstract Domain.obj h26))
  decide

theorem Visible.l_bundle {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points points)) e (fun M i => @Etching.Frame.bundle M (s M i)) 760 := by
  apply Visible.grow
  · let h1 := e.with points
    let h4 := h1.with points
    let h5 := h4.with (constant Element)
    let h10 := Domain.element.last h4
    let h15 := ((Domain.obj.last e).under Domain.obj).under Domain.element
    let h23 := (Domain.obj.last h1).under Domain.element
    let h24 := (((((z.elt).under Domain.obj).under Domain.obj).under Domain.element).ap h10).test h23
    let h25 := ((((((z.tag).under Domain.obj).under Domain.obj).under Domain.element).ap (h10.base)).test h15).and h24
    let h28 := ((z.set).under Domain.obj).ap (Domain.obj.abstract Domain.truth (Domain.element.some h25))
    exact (Domain.obj.abstract Domain.obj h28)
  decide

theorem Visible.l_nats {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=points) e (fun M i => @Etching.Frame.nats M (s M i)) 845 := by
  apply Visible.grow
  · let h2 := e.with points
    let h3 := h2.with (constant Nat)
    let h10 := (Domain.obj.last e).under Domain.num
    let h12 := Domain.num.some (((((z.dig).under Domain.obj).under Domain.num).ap (Domain.num.last h2)).test h10)
    exact ((z.set).ap (Domain.obj.abstract Domain.truth h12))
  decide

theorem Visible.l_small {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=points) e (fun M i => @Etching.Frame.small M (s M i)) 930 := by
  apply Visible.grow
  · let h2 := e.with points
    let h3 := h2.with (constant Type)
    let h10 := (Domain.obj.last e).under Domain.fam
    let h12 := Domain.fam.some (((((z.tag).under Domain.obj).under Domain.fam).ap (Domain.fam.last h2)).test h10)
    exact ((z.set).ap (Domain.obj.abstract Domain.truth h12))
  decide

end
end Census
