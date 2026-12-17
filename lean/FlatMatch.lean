import FlatMoves

namespace FlatTables
open Classical Census Harmonics
noncomputable section

def layers : Nat → Palette
  | 0 => coarse beginWith
  | k+1 => coarse (update (k+1) (layers k))

def selected (p : Test) :=
  ∃ q, layers (2^17) q ∧ p = fun z => ∃ M, q M z []

theorem everyLayer (k) : through (layers k) = algebra k := by
  induction k with
  | zero => rw [layers,throughCoarse,started,algebra]
  | succ k ih => rw [layers,throughCoarse,updateRead,ih,algebra]

theorem selection : selected = panel := by
  have e : rounds = 2^17 := rfl
  funext p
  apply propext
  unfold panel
  rw [e,← everyLayer]
  constructor
  · rintro ⟨q,a,rfl⟩
    exact ⟨_,⟨q,a,rfl⟩,rfl⟩
  rintro ⟨_,⟨q,a,rfl⟩,rfl⟩
  exact ⟨q,a,rfl⟩

def maximum (n : Nat) :=
  shattered selected n ∧ ∀ k, shattered selected k → ¬ n < k

theorem decides (n) : maximum n ↔ TreeColors.ninetyThirdEntry = n := by
  have h := TreeColors.ninetyThirdExact
  rw [maximum,selection]
  constructor
  · intro a
    exact Nat.le_antisymm (Nat.le_of_not_gt (a.2 _ h.1)) (h.2 _ a.1)
  rintro rfl
  exact ⟨h.1,fun k u => Nat.not_lt_of_le (h.2 k u)⟩

end
end FlatTables
