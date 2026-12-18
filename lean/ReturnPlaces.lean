import ClockRare
import DovetailSum

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

open TreeColors
attribute [local irreducible] archive hundredSixthEntry hundredSeventhEntry

theorem leading {x y d i : Nat} (h : x * 10^d < y) (l : i ≤ d) :
    x * 10^i < y ∧ x * 10^i / y = 0 := by
  have z := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.pow_le_pow_right (by decide) l)) h
  exact ⟨z, Nat.div_eq_of_lt z⟩

theorem under {t r y : Nat} (h : charge t r < y) :
    ∀ i ≤ places r,
      (t+r)*10^i < y ∧ (t+r)*10^i / y = 0 ∧ t*10^i / y = 0 := by
  intro i hi
  obtain ⟨a,b⟩ := leading (d:=places r) (x:=t+r) h hi
  exact ⟨a,b,Nat.div_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) a)⟩

theorem runInside {b c : Nat} (h : c ≤ b) : rerun c ≤ rerunSum b :=
  paid (List.mem_map_of_mem (f:=rerun) (List.mem_range.mpr (Nat.lt_succ_of_le h)))

theorem contains106 : hundredSixthEntry ≤ archive := by
  have u : Dovetail.Code.level ≤ rangeEnd hundredSixthEntry :=
    Nat.le_trans (by decide : Dovetail.Code.level ≤ 256)
      (Nat.le_trans hundredSixthLarge (Nat.le_of_lt (within _)))
  unfold archive
  exact Nat.le_trans (Nat.le_of_eq sameRun.symm) (runInside u)

theorem bundle {xs : List Nat} (ord : List.Pairwise Nat.lt xs)
    (h : 105 < xs.length) (e : xs[105] = hundredSixthEntry) :
    0 < (xs.take 106).sum ∧
    2^(charge (xs.take 106).sum archive) ≤ hundredSeventhEntry ∧
    ∀ i ≤ places archive,
      ((xs.take 106).sum + archive)*10^i < hundredSeventhEntry ∧
      ((xs.take 106).sum + archive)*10^i / hundredSeventhEntry = 0 ∧
      (xs.take 106).sum * 10^i / hundredSeventhEntry = 0 := by
  have r : xs[105] ≤ (xs.take 106).sum ∧ (xs.take 106).sum ≤ 106*xs[105] :=
    Horizon.prefixSum ord h
  obtain ⟨p,q⟩ := r
  rw [e] at p q
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) hundredSixthLarge) p,
    allDigits q, under (room q)⟩

end
end ReturnLaw.Transfer
