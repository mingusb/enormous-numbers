import ReturnRoute
import ClockCount
import ReturnLabels
import ReturnTransfer

namespace TreeColors
open ReturnLaw ReturnLaw.Transfer
noncomputable section
attribute [local irreducible] hundredFifthEntry hundredSixthEntry hundredSeventhEntry
  ReturnLaw.first archive

theorem hundredSeventhMinimum :
    ExactMinimum ReturnLaw.Transfer.bank hundredSeventhEntry := fullMinimum

theorem hundredSeventhOneWalk {xs : List Nat} (ord : List.Pairwise Nat.lt xs)
    (h : 105 < xs.length) (e : xs[105] = hundredSixthEntry) :
    ∃ n ∈ ReturnLaw.Transfer.bank, charge (xs.take 106).sum archive ≤ n ∧
      2^(charge (xs.take 106).sum archive) ≤ price [n] ∧ price [n] ∣ hundredSeventhEntry ∧
      ∀ k, Terminal [n] k → charge (xs.take 106).sum archive < k := by
  have l : (xs.take 106).sum ≤ 106*xs[105] := (Horizon.prefixSum ord h).2
  rw [e] at l
  exact rare l

theorem hundredSeventhFirst :
    2^(2^(2^hundredSixthEntry)) ≤ ReturnLaw.first := firstBound

theorem PlotScale.hundredSeventhJump :
    repeatOp unit (Summit.count Summit.rank107 hundredSixthEntry) hundredSixthEntry <
      hundredSeventhEntry :=
  (Summit.transfer107 ⟨hundredSixthLarge,Nat.le_refl _⟩).2

theorem hundredSeventhWins : hundredSixthEntry < hundredSeventhEntry := increases

theorem hundredSeventhWider : Altitude.Wider hundredFifthEntry hundredSixthEntry hundredSeventhEntry :=
  Fresh.shift hundredFifthLarge hundredSixthWins
    (Fresh.single hundredSixthLarge PlotScale.hundredSeventhJump)

theorem hundredSeventhLarge : 256 ≤ hundredSeventhEntry :=
  Nat.le_trans hundredSixthLarge (Nat.le_of_lt hundredSeventhWins)

end
end TreeColors
