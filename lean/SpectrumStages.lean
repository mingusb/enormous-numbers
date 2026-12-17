import CadenceVictory

/-! Numerical calibration. One stage now transforms an entire
operator. Sweeping over stages is itself iterated. -/
namespace Spectrum
open Classical
noncomputable section

abbrev Map := (Nat → Nat) → Nat → Nat

def stages (U : Map → Map) (T : Map) : Nat → Map
  | 0 => T
  | n+1 => U (stages U T n)

def chorus (U : Map → Map) (T : Map) (p : Nat → Nat) (x : Nat) :=
  stages U T (p x) p x

def tide := chorus (chorus Cadence.sweep) Cadence.flight

def roof (p : Nat → Nat) (x : Nat) := p (tide (Cadence.heightAt p) x + 2)

def below (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ roof p (j+1)

def ceiling (x : Nat) := roof Kinetic.pulse x

theorem matchesCeiling (i j) : (∃ Y, below Y i j) ↔ i ≤ ceiling (j+1) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩

end
end Spectrum
