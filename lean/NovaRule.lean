import ZenithVictory

/-! A measuring device for the final comparison. It is independent of the
tree constructor and its evaluator. Each step changes the operation that
acts on an entire hierarchy of function transformations. -/

namespace Nova
open Classical
noncomputable section

def variations : Nat → Zenith.Drive
  | 0 => Orbit.beyond
  | n+1 => Zenith.surge (variations n)

def part (n : Nat) := variations n Substitution.cross Strata.ring
  Spectrum.chorus (Spectrum.chorus Cadence.sweep) Cadence.flight

def tune (p : Nat → Nat) (x : Nat) := part (p x) p x

def height (p : Nat → Nat) (x : Nat) := p (tune (Zenith.height p) x + 2)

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
end Nova
