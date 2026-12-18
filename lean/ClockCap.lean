import ClockProfiles
import DovetailHorizon
import DovetailDigits

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

open TreeColors
attribute [local irreducible] Dovetail.finish budget

def cap (d k : Nat) := 2 ^ Dovetail.size (Horizon.waitFor (allowance d*k))

theorem sizeMono {m n : Nat} (h : m ≤ n) : Dovetail.size m ≤ Dovetail.size n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [Nat.add_succ, Dovetail.size]
    exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem finishMono {a b} (h : a ≤ b) : Dovetail.finish a ≤ Dovetail.finish b := by
  have p := (@Dovetail.cutoff b (Dovetail.finish b)).mp (Nat.le_refl _)
  exact Dovetail.cutoff.mpr ⟨Nat.le_trans h p.1,
    fun x g c => p.2 x g (Nat.lt_of_lt_of_le c h)⟩

theorem capBound {w d k} (h : w ≤ 1 + allowance d*k) : Dovetail.record w < cap d k := by
  rw [Nat.add_comm] at h
  unfold Dovetail.record Dovetail.output
  have z := Dovetail.packBound (Dovetail.trace (Dovetail.finish w))
  rw [Dovetail.traceCount] at z
  exact Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide) (sizeMono (finishMono h)))

end
end ReturnLaw.Transfer
