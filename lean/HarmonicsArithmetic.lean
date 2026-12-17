import HarmonicsClass

namespace Harmonics
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_add {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt Nat) (wires (fixedAt Nat) (fixedAt Nat)))) e (fun _ _ => Nat.add) 100 := by
  apply Gate.grow
  · let h2 := Form.num.map (Form.num.map Form.num)
    let h3 := e.with (Form.num.map (Form.num.map Form.num))
    let h4 := h3.with Form.num
    let h6 := (h2.here e).under Form.num
    let h7 := Form.num.here h3
    let h13 := h4.with Form.num
    let h16 := (h6.under Form.num).ap (h7.under Form.num)
    let h17 := Form.num.here h4
    let h24 := Form.num.every (Form.num.every ((h16.ap (h17.succ)).test ((h16.ap h17).succ)))
    refine h2.solve ((Form.num.every (((h6.ap h7).ap (Gate.nat 0 h4)).test h7)).and h24) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext x y
      induction y with
      | zero => rw [a]; rfl
      | succ k ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_mul {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt Nat) (wires (fixedAt Nat) (fixedAt Nat)))) e (fun _ _ => Nat.mul) 200 := by
  apply Gate.grow
  · let h2 := Form.num.map (Form.num.map Form.num)
    let h3 := e.with (Form.num.map (Form.num.map Form.num))
    let h4 := h3.with Form.num
    let h6 := (h2.here e).under Form.num
    let h7 := Form.num.here h3
    let h9 := Gate.nat 0 h4
    let h15 := h7.under Form.num
    let h16 := (h6.under Form.num).ap h15
    let h17 := Form.num.here h4
    let h24 := (h16.ap (h17.succ)).test (((Gate.l_add (h4.with Form.num)).ap (h16.ap h17)).ap h15)
    let h27 := (Form.num.every (((h6.ap h7).ap h9).test h9)).and (Form.num.every (Form.num.every h24))
    refine h2.solve h27 ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext x y
      induction y with
      | zero => rw [a]; rfl
      | succ k ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_pow {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt Nat) (wires (fixedAt Nat) (fixedAt Nat)))) e (fun _ _ => Nat.pow) 300 := by
  apply Gate.grow
  · let h2 := Form.num.map (Form.num.map Form.num)
    let h3 := e.with (Form.num.map (Form.num.map Form.num))
    let h4 := h3.with Form.num
    let h6 := (h2.here e).under Form.num
    let h7 := Form.num.here h3
    let h16 := h7.under Form.num
    let h17 := (h6.under Form.num).ap h16
    let h18 := Form.num.here h4
    let h25 := (h17.ap (h18.succ)).test (((Gate.l_mul (h4.with Form.num)).ap (h17.ap h18)).ap h16)
    let h27 := Form.num.every (Form.num.every h25)
    refine h2.solve ((Form.num.every (((h6.ap h7).ap (Gate.nat 0 h4)).test (Gate.nat 1 h4))).and h27) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext x y
      induction y with
      | zero => rw [a]; rfl
      | succ k ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_lt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (fixedAt Nat) (wires (fixedAt Nat) (fixedAt Prop)))) e (fun _ _ => Nat.lt) 160 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h8 := (Gate.l_add (h2.with Form.num)).ap (((Form.num.here e).under Form.num).under Form.num)
    let h15 := Form.num.some ((h8.ap ((Form.num.here h2).succ)).test ((Form.num.here h1).under Form.num))
    refine (Form.num.abstract (Form.num.map Form.truth) (Form.num.abstract Form.truth h15)).congr ?_
    intro M i
    funext a b
    apply propext
    change Nat at a b
    change (∃ k : Nat, a + (k+1) = b) ↔ a < b
    constructor
    · rintro ⟨k,w⟩
      omega
    intro h
    exact ⟨b-(a+1),by omega⟩
  decide

end
end Harmonics
