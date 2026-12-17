import HarmonicsDelays

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}

set_option maxRecDepth 4096
attribute [local irreducible] Form Desk.with rack

def desk : Desk Clock := ⟨0,Form.num⟩

theorem recorded {b : Type 2 → Nat → Prop} {p : Stream}
    (h : Gate (F:=wires Clock Flag) desk (fun Y _ => b Y) 2900)
    (e : ∀ i, (∃ Y, b Y i) ↔ p i = true) : bank p := by
  have f := (h Form.num).ap Form.num.self
  have a := f.grow (m:=limit) (by decide)
  refine ⟨fun Y i => ULift.up (b Y i.down),a,?_⟩
  funext i
  unfold output
  by_cases h' : p i = true
  · exact h'.trans (decide_eq_true ((e i).mpr h')).symm
  have z : ¬ ∃ Y, b Y i := fun t => h' ((e i).mp t)
  exact (Bool.eq_false_iff.mpr h').trans (decide_eq_false z).symm

theorem twoDelays : bank (pulse Chime.delay) ∧ bank (train Chime.delay) := by
  constructor
  · exact recorded (Gate.q_tone desk) (fun i => (Chime.heard i).trans (by simp [pulse]))
  exact recorded (Gate.q_rhythm desk) (fun i => (Chime.repeated i).trans (by simp [train]))

theorem periodCost : 2 * (Chime.delay + 1) ≤ demand :=
  requires finiteBank twoDelays.1 twoDelays.2

end
end Harmonics
