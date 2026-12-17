import StrataGain

namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetySeventhCount : ∃ l, Locks.exactList Locks.authorizations l ∧
    ninetySeventhEntry = l.length := Locks.enumeration _

theorem ninetySeventhAll (n) :
    (Locks.arrangements n).Nodup ∧ (Locks.arrangements n).length = Locks.factorial n ∧
      ∀ f, f ∈ Locks.arrangements n ↔ Locks.acts n f :=
  ⟨Locks.noRepeat n,Locks.many n,Locks.all n⟩

theorem ninetySeventhExact {l n} (u : Locks.complete l n) (v : Locks.limits l n) :
    Locks.order l = Locks.factorial n := Locks.exactOrder u v

theorem ninetySeventhColumns {p} (h : p ∈ Distances.columns) :
    Locks.legible p := Locks.allColumns h

theorem ninetySeventhBudget : Locks.operations.length = 79 ∧ Locks.expense + 3 ≤ Locks.budget :=
  ⟨Locks.budgetSize,Locks.within⟩

theorem ninetySeventhAdmission : Locks.block Strata.limit ∈ Locks.authorizations :=
  Locks.admitted Strata.game

theorem ninetySeventhSize :
    ∃ n, ninetySixthEntry ≤ n ∧ Locks.factorial (Strata.limit n + 1) ≤ ninetySeventhEntry :=
  Strata.countPermutations

theorem ninetySeventhFactor {n m} (h : n ≤ m) : Locks.factorial n ≤ Locks.factorial m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))

namespace Summit

def rank97 := Strata.peak (step (count rank96))

theorem doubleRow97 {x} (h : 256 ≤ x) : 2*step (count rank96) x < rank97 x :=
  Strata.swift _ (Chime.rowSpeed rank96) _ h

theorem beyond97 {x} (h : 256 ≤ x) : step (count rank96) x < rank97 x := by
  have := doubleRow97 h
  omega

theorem higher97 : Higher rank96 rank97 := by
  intro x h
  have := doubleRow97 h
  have := indexUnder rank96 h
  omega

theorem extra97 {x i} (h : 256 ≤ x) (u : i < step (count rank96) x) :
    2 * Strata.levels (Strata.ring Spectrum.chorus) (Spectrum.chorus Cadence.sweep) i
      Cadence.flight (step (count rank96)) x < rank97 x :=
  Strata.base.next.dominates Spectrum.diagonal.more Cadence.takesOff (Chime.rowSpeed rank96) h u

theorem factorial97 {x} (w : fits x ninetySixthEntry) :
    Locks.factorial (2^(step (count rank97) x) + 2) ≤ ninetySeventhEntry := by
  obtain ⟨n,u,v⟩ := ninetySeventhSize
  have t := Strata.measure ⟨w.1,Nat.le_trans w.2 u⟩
  exact Nat.le_trans (ninetySeventhFactor (Nat.succ_le_succ t)) v

theorem measured97 {x} (w : fits x ninetySixthEntry) :
    2^(step (count rank97) x) < ninetySeventhEntry :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (Nat.le_trans
    (Locks.enough (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _))) (factorial97 w))

theorem transfer97 {x} (w : fits x ninetySixthEntry) :
    fits (step (count rank97) x) ninetySeventhEntry ∧
    step (count rank97) x < ninetySeventhEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured97 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank97 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem ninetySeventhJump :
    repeatOp unit (Summit.count Summit.rank97 ninetySixthEntry) ninetySixthEntry < ninetySeventhEntry :=
  (Summit.transfer97 ⟨ninetySixthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetySeventhWins : ninetySixthEntry < ninetySeventhEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetySixthLarge))
    (Fresh.single ninetySixthLarge PlotScale.ninetySeventhJump)

theorem ninetySeventhWider : Altitude.Wider ninetyFifthEntry ninetySixthEntry ninetySeventhEntry :=
  Fresh.shift ninetyFifthLarge ninetySixthWins (Fresh.single ninetySixthLarge PlotScale.ninetySeventhJump)

theorem ninetySeventhLarge : 256 ≤ ninetySeventhEntry :=
  Nat.le_trans ninetySixthLarge (Nat.le_of_lt ninetySeventhWins)

end
end TreeColors
