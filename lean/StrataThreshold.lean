import LocksBlock

namespace Strata
open Classical
noncomputable section

open Spectrum (Map)

abbrev Update := Map → Map

def levels (V : Update → Update) (U : Update) : Nat → Update
  | 0 => U
  | n+1 => V (levels V U n)

def ring (V : Update → Update) (U : Update) (T : Map) (p : Nat → Nat) (x : Nat) :=
  levels V U (p x) T p x

def peak := ring (ring Spectrum.chorus) (Spectrum.chorus Cadence.sweep) Cadence.flight

def threshold (p : Nat → Nat) (x : Nat) := p (peak (Spectrum.roof p) x + 2)

def pass (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ threshold p (j+1)

def limit (x : Nat) := threshold Kinetic.pulse x

theorem passes (i j) : (∃ Y, pass Y i j) ↔ i ≤ limit (j+1) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩

end
end Strata
