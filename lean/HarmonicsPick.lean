import HarmonicsArithmetic

namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_singleOr {I : Sorts.{u}} [Pass I] (e : Desk I) {F : Type 2 → Type v} [Pass F] (zF : Form F 16) :
    Gate (F:=(wires F (wires (wires F (fixedAt Prop)) F))) e (fun M _ => @Frame.singleOr (F M)) 180 := by
  apply Gate.grow
  · let h1 := zF.map Form.truth
    let h3 := zF.map (h1.map zF)
    let h4 := e.with (zF.map ((zF.map Form.truth).map zF))
    let h5 := h4.with zF
    let h6 := h5.with (zF.map Form.truth)
    let h7 := h6.with zF
    let h8 := h1.here h5
    let h9 := h8.under zF
    let h10 := zF.here h6
    let h12 := h7.with zF
    let h14 := zF.here h7
    let h20 := (h9.ap h10).and (zF.every (((h9.under zF).ap h14).imp ((h10.under zF).test h14)))
    let h23 := ((h3.here e).under zF).under h1
    let h26 := (zF.here h4).under h1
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

theorem Gate.l_select {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires (wires varying (fixedAt Prop)) varying)) e (fun M i => @Etching.Frame.select M (s M i)) 320 := by
  apply Gate.grow
  · let h1 := Form.obj.map Form.truth
    let h2 := e.with (Form.obj.map Form.truth)
    let h9 := (Gate.l_singleOr h2 (Form.obj.fix (by decide))).ap (((z.dig).under h1).ap (Gate.nat 0 h2))
    exact (h1.abstract Form.obj (h9.ap (h1.here e)))
  decide

theorem Gate.l_count {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying (fixedAt Nat))) e (fun M i => @Etching.Frame.count M (s M i)) 405 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h6 := h1.with Form.num
    let h13 := (Form.obj.here e).under Form.num
    let h14 := ((((z.dig).under Form.obj).under Form.num).ap (Form.num.here h1)).test h13
    let h15 := Form.num.abstract Form.truth h14
    let h16 := ((Gate.l_singleOr h1 (Form.num.fix (by decide))).ap (Gate.nat 0 h1)).ap h15
    exact (Form.obj.abstract Form.num h16)
  decide

theorem Gate.l_contains {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying (wires varying (fixedAt Prop)))) e (fun M i => @Etching.Frame.contains M (s M i)) 490 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h2 := h1.with Form.obj
    let h3 := Form.obj.map Form.truth
    let h6 := h3.here h2
    let h15 := ((((z.set).under Form.obj).under Form.obj).under h3).ap h6
    let h19 := h6.ap ((Form.obj.here h1).under h3)
    let h20 := ((((Form.obj.here e).under Form.obj).under h3).test h15).and h19
    let h22 := h3.some (((Gate.l_narrow (h2.with (Form.obj.map Form.truth))).ap h6).and h20)
    exact (Form.obj.abstract h3 (Form.obj.abstract Form.truth h22))
  decide

theorem Gate.l_fst {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying varying)) e (fun M i => @Etching.Frame.fst M (s M i)) 575 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h4 := h1.with Form.obj
    let h5 := h4.with Form.obj
    let h14 := (Form.obj.here h1).under Form.obj
    let h17 := (((((z.join).under Form.obj).under Form.obj).under Form.obj).ap h14).ap (Form.obj.here h4)
    let h19 := Form.obj.some ((((Form.obj.here e).under Form.obj).under Form.obj).test h17)
    let h21 := ((Gate.l_select z).under Form.obj).ap (Form.obj.abstract Form.truth h19)
    exact (Form.obj.abstract Form.obj h21)
  decide

theorem Gate.l_snd {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying varying)) e (fun M i => @Etching.Frame.snd M (s M i)) 660 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h4 := h1.with Form.obj
    let h5 := h4.with Form.obj
    let h16 := (Form.obj.here h1).under Form.obj
    let h17 := (((((z.join).under Form.obj).under Form.obj).under Form.obj).ap (Form.obj.here h4)).ap h16
    let h19 := Form.obj.some ((((Form.obj.here e).under Form.obj).under Form.obj).test h17)
    let h21 := ((Gate.l_select z).under Form.obj).ap (Form.obj.abstract Form.truth h19)
    exact (Form.obj.abstract Form.obj h21)
  decide

theorem Gate.l_read {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying (wires varying varying))) e (fun M i => @Etching.Frame.read M (s M i)) 745 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h2 := h1.with Form.obj
    let h6 := h2.with Form.obj
    let h13 := ((Form.obj.here e).under Form.obj).under Form.obj
    let h20 := (Form.obj.here h1).under Form.obj
    let h23 := (((((z.join).under Form.obj).under Form.obj).under Form.obj).ap h20).ap (Form.obj.here h2)
    let h24 := (((((Gate.l_contains z).under Form.obj).under Form.obj).under Form.obj).ap h13).ap h23
    let h26 := (((Gate.l_select z).under Form.obj).under Form.obj).ap (Form.obj.abstract Form.truth h24)
    exact (Form.obj.abstract (Form.obj.map Form.obj) (Form.obj.abstract Form.obj h26))
  decide

theorem Gate.l_bundle {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=(wires varying varying)) e (fun M i => @Etching.Frame.bundle M (s M i)) 830 := by
  apply Gate.grow
  · let h1 := e.with Form.obj
    let h4 := h1.with Form.obj
    let h5 := h4.with Form.element
    let h10 := Form.element.here h4
    let h15 := ((Form.obj.here e).under Form.obj).under Form.element
    let h23 := (Form.obj.here h1).under Form.element
    let h24 := (((((z.elt).under Form.obj).under Form.obj).under Form.element).ap h10).test h23
    let h25 := ((((((z.tag).under Form.obj).under Form.obj).under Form.element).ap (h10.base)).test h15).and h24
    let h28 := ((z.set).under Form.obj).ap (Form.obj.abstract Form.truth (Form.element.some h25))
    exact (Form.obj.abstract Form.obj h28)
  decide

theorem Gate.l_nats {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=varying) e (fun M i => @Etching.Frame.nats M (s M i)) 915 := by
  apply Gate.grow
  · let h2 := e.with Form.obj
    let h3 := h2.with Form.num
    let h10 := (Form.obj.here e).under Form.num
    let h12 := Form.num.some (((((z.dig).under Form.obj).under Form.num).ap (Form.num.here h2)).test h10)
    exact ((z.set).ap (Form.obj.abstract Form.truth h12))
  decide

theorem Gate.l_small {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Gate (F:=varying) e (fun M i => @Etching.Frame.small M (s M i)) 1000 := by
  apply Gate.grow
  · let h2 := e.with Form.obj
    let h3 := h2.with Form.fam
    let h10 := (Form.obj.here e).under Form.fam
    let h12 := Form.fam.some (((((z.tag).under Form.obj).under Form.fam).ap (Form.fam.here h2)).test h10)
    exact ((z.set).ap (Form.obj.abstract Form.truth h12))
  decide

end
end Harmonics
