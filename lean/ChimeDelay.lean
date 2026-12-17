import HarmonicsSize

/-! Numerical calibration only. This section is downstream of
the independent definition in ColorHarmonics. -/
namespace Chime
open TreeColors
noncomputable section

def twice (p : Nat → Nat) (x) := p (p x)

def run (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (run f x n)

def promote (p : Nat → Nat) (x : Nat) := run p x (p x)

def advance (T : (Nat → Nat) → Nat → Nat) (p : Nat → Nat) : Nat → Nat → Nat
  | 0 => p
  | n+1 => T (advance T p n)

def first (p : Nat → Nat) (x : Nat) :=
  advance promote p (p x) x

def second (p : Nat → Nat) (x : Nat) :=
  advance first p (first p x) x

def height (p : Nat → Nat) (x : Nat) := p (second (twice p) x + 2)

def tone (M : Type 2) (i : Nat) :=
  ∃ p, Harmonics.traceOf M p ∧ i = height p ninetyThirdEntry

def rhythm (M : Type 2) (i : Nat) :=
  ∃ p, Harmonics.traceOf M p ∧ ∃ j,
    i = height p ninetyThirdEntry + (height p ninetyThirdEntry + 1) * j

def delay := height Kinetic.pulse ninetyThirdEntry

theorem heard (i) : (∃ M, tone M i) ↔ i = delay := by
  constructor
  · rintro ⟨M,p,u,rfl⟩
    rw [← (Harmonics.traceExactly _).mp ⟨M,u⟩]
    rfl
  rintro rfl
  obtain ⟨M,u⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨M,_,u,rfl⟩

theorem repeated (i) : (∃ M, rhythm M i) ↔ i % (delay+1) = delay := by
  constructor
  · rintro ⟨M,p,u,j,rfl⟩
    rw [← (Harmonics.traceExactly _).mp ⟨M,u⟩]
    change (delay + (delay+1) * j) % (delay+1) = delay
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
  intro h
  obtain ⟨M,u⟩ := (Harmonics.traceExactly _).mpr rfl
  have v := Nat.mod_add_div i (delay+1)
  rw [h] at v
  exact ⟨M,_,u,_,v.symm⟩

end
end Chime
