import ExchangeTransfer

/-! This scale is used only in the comparison. The input determines
how often to lift the action on whole transformations. -/
namespace Apogee
open Classical
noncomputable section

open Orbit (Climb beyond)

def variations : Nat → Climb
  | 0 => Substitution.cross
  | n+1 => beyond (variations n)

def part (n : Nat) :=
  variations n Strata.ring Spectrum.chorus (Spectrum.chorus Cadence.sweep) Cadence.flight

def tune (p : Nat → Nat) (x : Nat) := part (p x) p x

def height (p : Nat → Nat) (x : Nat) := p (tune (Orbit.height p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p (2^(j+1))

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ i ≤ limit (2^(j+1)) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩

end
end Apogee
