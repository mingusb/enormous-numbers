import CadenceOffsets

/-! The calibration of the rooks uses a diagonal over operators.
It is used only to establish a lower bound on the independent game. -/
namespace Cadence
open Classical
noncomputable section


def accelerate (T : (Nat → Nat) → Nat → Nat) (p : Nat → Nat) (x : Nat) :=
  Chime.advance T p (T p x) x

def shelves (T : (Nat → Nat) → Nat → Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0 => T
  | n+1 => accelerate (shelves T n)

def sweep (T : (Nat → Nat) → Nat → Nat) (p : Nat → Nat) (x : Nat) :=
  shelves T (p x) p x

def flight (p : Nat → Nat) := sweep (sweep Chime.second) p

def heightAt (p : Nat → Nat) (x : Nat) :=
  p (flight (Chime.height p) x + 2)

def testAt (Y : Type 2) (b : Nat → Bool) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ ∃ k m, returns b k ∧ firstCommon k m ∧
    heightAt p (k+m) ≤ i+j

def quota (k m : Nat) := heightAt Kinetic.pulse (k+m)

theorem costed {k m b} (h : returns b k) (u : firstCommon k m) (i j) :
    (∃ Y, testAt Y b i j) ↔ quota k m ≤ i+j := by
  constructor
  · rintro ⟨Y,p,s,k',m',b',c',v⟩
    have e : k' = k := Nat.le_antisymm (b'.2 _ h.1) (h.2 _ b'.1)
    subst k'
    have t : m' = m := Nat.le_antisymm (c'.2 _ u.1) (u.2 _ c'.1)
    subst m'
    rw [← (Harmonics.traceExactly p).mp ⟨Y,s⟩] at v
    exact v
  intro t
  obtain ⟨Y,l⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,l,k,m,h,u,t⟩

end
end Cadence
