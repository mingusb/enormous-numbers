import TicketsMax

namespace Substitution
open Classical
noncomputable section

open Strata (Update)
open Spectrum (Map)

abbrev Shift := Update → Update

def recur (W : Shift → Shift) (V : Shift) : Nat → Shift
  | 0 => V
  | n+1 => W (recur W V n)

def cross (W : Shift → Shift) (V : Shift) (U : Update) (T : Map) (p : Nat → Nat) (x : Nat) :=
  recur W V (p x) U T p x

def stepUp := cross (cross Strata.ring) Spectrum.chorus
  (Spectrum.chorus Cadence.sweep) Cadence.flight

def liftAt (p : Nat → Nat) (x : Nat) := p (stepUp (Octave.height p) x + 2)

def passage (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ liftAt p ((j+1)*(j+1))

def limit := liftAt Kinetic.pulse

theorem answer (i j) : (∃ Y, passage Y i j) ↔ i ≤ limit (Tickets.area j) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩

end
end Substitution
