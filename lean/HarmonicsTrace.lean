import HarmonicsClock

/-! An old clock used solely in the proof of a lower bound.
The variable carrier lets a single circuit work in every model. -/
namespace Harmonics
open Classical Etching
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

def traceOf (M : Type 2) (p : Nat → Nat) :=
  ∃ (d : Nat → M) (t : Type → M) (u : Point.{0} → M)
    (j : M → M → M) (b : (M → Prop) → M),
    grades d t u j b ∧ separated d t u j b ∧ generated d t u j b ∧
    Frame.tick ⟨d,t,u,j,b⟩ = p

theorem traceExactly (p) : (∃ M, traceOf M p) ↔ Kinetic.pulse = p := by
  constructor
  · rintro ⟨M,d,t,u,j,b,h,s,g,rfl⟩
    have h' : Fits ⟨d,t,u,j,b⟩ := ⟨h,s,g⟩
    exact funext h'.sameTick
  rintro rfl
  exact ⟨_,canonical.dig,canonical.tag,canonical.elt,canonical.join,canonical.set,
    canonicalGrades,canonicalSeparation,canonicalGenerated,(funext canonicalFits.sameTick).symm⟩

theorem Gate.l_traceOf {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) Flag)) e (fun M _ => @traceOf M) 2800 := by
  apply Gate.grow
  · let h1 := e.with (Form.num.map Form.num)
    let h2 := Form.num.map Form.obj
    let h3 := h1.with (Form.num.map Form.obj)
    let h4 := Form.fam.map Form.obj
    let h5 := h3.with (Form.fam.map Form.obj)
    let h6 := Form.element.map Form.obj
    let h7 := h5.with (Form.element.map Form.obj)
    let h9 := Form.obj.map (Form.obj.map Form.obj)
    let h10 := h7.with (Form.obj.map (Form.obj.map Form.obj))
    let h12 := (Form.obj.map Form.truth).map Form.obj
    let h13 := h10.with ((Form.obj.map Form.truth).map Form.obj)
    let h19 := ((((h2.here h1).under h4).under h6).under h9).under h12
    let h24 := (((h4.here h3).under h6).under h9).under h12
    let h28 := ((h6.here h5).under h9).under h12
    let h31 := (h9.here h7).under h12
    let h33 := h12.here h10
    let h54 := ((((((Form.num.map Form.num).here e).under h2).under h4).under h6).under h9).under h12
    let h55 := (Gate.l_tick (Coordinates.pack h19 h24 h28 h31 h33 (by decide))).test h54
    let h56 := ((((((Gate.l_generated h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h55
    let h57 := ((((((Gate.l_separated h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h56
    let h60 := h9.some (h12.some (((((((Gate.l_grades h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h57))
    exact ((Form.num.map Form.num).abstract Form.truth (h2.some (h4.some (h6.some h60))))
  decide


end
end Harmonics
