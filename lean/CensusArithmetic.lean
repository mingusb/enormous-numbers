import CensusClass

namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_add {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (arrows (constant Nat) (constant Nat)))) e (fun _ _ => Nat.add) 100 := by
  apply Visible.grow
  · let h2 := Domain.num.arrow (Domain.num.arrow Domain.num)
    let h3 := e.with (arrows (constant Nat) (arrows (constant Nat) (constant Nat)))
    let h4 := h3.with (constant Nat)
    let h6 := (h2.last e).under Domain.num
    let h7 := Domain.num.last h3
    let h13 := h4.with (constant Nat)
    let h16 := (h6.under Domain.num).ap (h7.under Domain.num)
    let h17 := Domain.num.last h4
    let h24 := Domain.num.every (Domain.num.every ((h16.ap (h17.succ)).test ((h16.ap h17).succ)))
    refine h2.solve ((Domain.num.every (((h6.ap h7).ap (Visible.nat 0 h4)).test h7)).and h24) ?_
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

theorem Visible.l_mul {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (arrows (constant Nat) (constant Nat)))) e (fun _ _ => Nat.mul) 200 := by
  apply Visible.grow
  · let h2 := Domain.num.arrow (Domain.num.arrow Domain.num)
    let h3 := e.with (arrows (constant Nat) (arrows (constant Nat) (constant Nat)))
    let h4 := h3.with (constant Nat)
    let h6 := (h2.last e).under Domain.num
    let h7 := Domain.num.last h3
    let h9 := Visible.nat 0 h4
    let h15 := h7.under Domain.num
    let h16 := (h6.under Domain.num).ap h15
    let h17 := Domain.num.last h4
    let h24 := (h16.ap (h17.succ)).test (((Visible.l_add (h4.with (constant Nat))).ap (h16.ap h17)).ap h15)
    let h27 := (Domain.num.every (((h6.ap h7).ap h9).test h9)).and (Domain.num.every (Domain.num.every h24))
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

theorem Visible.l_pow {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (arrows (constant Nat) (constant Nat)))) e (fun _ _ => Nat.pow) 300 := by
  apply Visible.grow
  · let h2 := Domain.num.arrow (Domain.num.arrow Domain.num)
    let h3 := e.with (arrows (constant Nat) (arrows (constant Nat) (constant Nat)))
    let h4 := h3.with (constant Nat)
    let h6 := (h2.last e).under Domain.num
    let h7 := Domain.num.last h3
    let h16 := h7.under Domain.num
    let h17 := (h6.under Domain.num).ap h16
    let h18 := Domain.num.last h4
    let h25 := (h17.ap (h18.succ)).test (((Visible.l_mul (h4.with (constant Nat))).ap (h17.ap h18)).ap h16)
    let h27 := Domain.num.every (Domain.num.every h25)
    refine h2.solve ((Domain.num.every (((h6.ap h7).ap (Visible.nat 0 h4)).test (Visible.nat 1 h4))).and h27) ?_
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

theorem Visible.l_lt {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (arrows (constant Nat) (constant Prop)))) e (fun _ _ => Nat.lt) 160 := by
  apply Visible.grow
  · let h1 := e.with (constant Nat)
    let h2 := h1.with (constant Nat)
    let h8 := (Visible.l_add (h2.with (constant Nat))).ap (((Domain.num.last e).under Domain.num).under Domain.num)
    let h15 := Domain.num.some ((h8.ap ((Domain.num.last h2).succ)).test ((Domain.num.last h1).under Domain.num))
    refine (Domain.num.abstract (Domain.num.arrow Domain.truth) (Domain.num.abstract Domain.truth h15)).congr ?_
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
end Census
