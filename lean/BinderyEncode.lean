import BinderyForm
import LocksCore

/-! Comparison only. A root with an ordered list of children gives a
unique binary decomposition by separating its first child. -/
namespace Bindery
open Classical
noncomputable section

open Locks

def plant : Object → Spin
  | .literal i v => .root i v []
  | .pair x y => join (plant x) (plant y)

theorem leaf {x y i v} : join x y ≠ .root i v [] := by
  cases x
  simp [join]

theorem split {w x y z} (e : join w x = join y z) : w = y ∧ x = z := by
  cases w
  cases y
  simp only [join,Spin.root.injEq,List.cons.injEq] at e
  exact ⟨by simp only [Spin.root.injEq]; exact ⟨e.1,e.2.1,e.2.2.2⟩,e.2.2.1⟩

theorem injective {x y} (e : plant x = plant y) : x = y := by
  induction x generalizing y with
  | literal i v =>
    cases y with
    | literal j w => simp [plant] at e; rw [e.1,e.2]
    | pair _ _ => exact absurd e.symm leaf
  | pair _ _ a b =>
    cases y with
    | literal _ _ => exact absurd e leaf
    | pair _ _ =>
      rw [plant,plant] at e
      rw [a (split e).1,b (split e).2]

theorem covers (z : Spin) : ∃ o, plant o = z := by
  cases z with
  | root i v l =>
    cases l with
    | nil => exact ⟨.literal i v,rfl⟩
    | cons h t =>
      obtain ⟨x,r⟩ := covers (.root i v t)
      obtain ⟨y,s⟩ := covers h
      exact ⟨.pair x y,by rw [plant,r,s];rfl⟩
termination_by sizeOf z
decreasing_by all_goals simp_wf; omega

def unplant (z : Spin) := choose (covers z)
@[simp] theorem right (z : Spin) : plant (unplant z) = z := choose_spec (covers z)
@[simp] theorem back (x : Object) : unplant (plant x) = x := injective (right _)

end
end Bindery
