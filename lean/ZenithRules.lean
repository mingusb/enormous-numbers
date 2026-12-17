import GallerySpan

/-! A comparison scale. A drive acts on the entire sequence of
transformations, one function type above an Orbit climb. -/

namespace Zenith
open Classical
noncomputable section
open Orbit (Climb Turn)
open Substitution (Shift)

abbrev Drive := Climb → Climb

def cycles (f : Drive) (s : Climb) : Nat → Climb
  | 0 => s
  | n+1 => f (cycles f s n)

def surge (f : Drive) (s : Climb) (w : Turn) (v : Shift) (u : Strata.Update)
    (t : Spectrum.Map) (p : Nat → Nat) (x : Nat) :=
  cycles f s (p x) w v u t p x

def flight := surge (surge Orbit.beyond) Substitution.cross Strata.ring
  Spectrum.chorus (Spectrum.chorus Cadence.sweep) Cadence.flight

def height (p : Nat → Nat) (x : Nat) := p (flight (Apogee.height p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p ((j+1)*(j+1))

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ Galleries.cover limit i j := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩

end
end Zenith
