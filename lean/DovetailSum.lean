import DovetailHorizon

namespace TreeColors
open Dovetail Horizon
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry
  Code.width Dovetail.finish Horizon.span distance rush

theorem Horizon.sumLimit {a : Nat} {xs : List Nat} (b : ∀ x ∈ xs, x ≤ a) :
    xs.sum ≤ xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun y p => b y (List.mem_cons_of_mem _ p))
      (b x List.mem_cons_self)

theorem Horizon.prefixSum {xs : List Nat} (ord : List.Pairwise Nat.lt xs)
    {i : Nat} (h : i < xs.length) :
    xs[i] ≤ (xs.take (i+1)).sum ∧ (xs.take (i+1)).sum ≤ (i+1)*xs[i] := by
  have e : (xs.take (i+1)).length = i+1 := by
    rw [List.length_take,Nat.min_eq_left h]
  constructor
  · apply Code.paid
    have a : i < (xs.take (i+1)).length := by rw [e];exact Nat.lt_succ_self _
    exact List.mem_iff_getElem.mpr ⟨i,a,List.getElem_take⟩
  · have b : ∀ x ∈ xs.take (i+1), x ≤ xs[i] := by
      intro x hx
      obtain ⟨j,u,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take]
      rw [e] at u
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl | l
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp ord) j i (Nat.lt_trans l h) h l)
    have t := sumLimit b
    rw [e] at t
    exact t

theorem Horizon.firstGroup {xs : List Nat} (ord : List.Pairwise Nat.lt xs)
    (h : 104 < xs.length) :
    xs[104] ≤ (xs.take 105).sum ∧ (xs.take 105).sum ≤ 105 * xs[104] :=
  prefixSum ord h

theorem hundredSixthTruncation {b d : Nat} (h : b ≤ 105 * hundredFifthEntry)
    (w : d ≤ distance hundredFifthEntry + 1) :
    b * 10^d < hundredSixthEntry ∧ b * 10^d / hundredSixthEntry = 0 := by
  have u := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) w)) hundredSixthDecimal
  exact ⟨u,Nat.div_eq_of_lt u⟩

/-- This form can be applied to the actual ordered list of records.
The comparison applies to their sum, not merely to each separately. -/
theorem hundredSixthCombined {xs : List Nat} (ord : List.Pairwise Nat.lt xs)
    (h : 104 < xs.length) (e : xs[104] = hundredFifthEntry) :
    0 < (xs.take 105).sum ∧
      ∀ d ≤ distance hundredFifthEntry + 1,
        (xs.take 105).sum * 10^d < hundredSixthEntry ∧
        (xs.take 105).sum * 10^d / hundredSixthEntry = 0 := by
  have v : hundredFifthEntry ≤ (xs.take 105).sum ∧
      (xs.take 105).sum ≤ 105 * hundredFifthEntry := by
    rw [← e]
    exact Horizon.firstGroup ord h
  have a : 0 < hundredFifthEntry := Nat.lt_of_lt_of_le (by decide) hundredFifthLarge
  exact ⟨Nat.lt_of_lt_of_le a v.1,fun _ w => hundredSixthTruncation v.2 w⟩

end
end TreeColors
