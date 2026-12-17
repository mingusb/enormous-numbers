import CaucusTransfer

/-! Only the certificate uses this hierarchy. Its index conducts
as many rounds of whole-operator substitution as the input allows. -/
namespace Crescendo
open Classical
noncomputable section

open Substitution (Shift cross)
open Strata (ring)

def variations : Nat → Shift → Shift
  | 0 => ring
  | n+1 => cross (variations n)

def part (n : Nat) :=
  variations n Spectrum.chorus (Spectrum.chorus Cadence.sweep) Cadence.flight

def tune (p : Nat → Nat) (x : Nat) := part (p x) p x

def height (p : Nat → Nat) (x : Nat) := p (tune (Substitution.liftAt p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p (2^j+1)

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ i ≤ limit (2^j+1) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩

end
end Crescendo
