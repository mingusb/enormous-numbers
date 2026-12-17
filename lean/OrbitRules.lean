import ParityWidth

/-! A comparison scale above the substitution rule. Each stage changes
the operation that transforms whole substitution rules. -/
namespace Orbit
open Classical
noncomputable section

open Substitution (Shift cross)
open Strata (ring)

abbrev Turn := Shift → Shift
abbrev Climb := Turn → Turn

def circuit (f : Climb) (w : Turn) : Nat → Turn
  | 0 => w
  | n+1 => f (circuit f w n)

def beyond (f : Climb) (w : Turn) (v : Shift) (u : Strata.Update)
    (t : Spectrum.Map) (p : Nat → Nat) (x : Nat) :=
  circuit f w (p x) v u t p x

def flight := beyond (beyond cross) ring Spectrum.chorus
  (Spectrum.chorus Cadence.sweep) Cadence.flight

def height (p : Nat → Nat) (x : Nat) := p (flight (Crescendo.height p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p (3^(j+1))

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ i ≤ limit (3^(j+1)) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩

end
end Orbit
