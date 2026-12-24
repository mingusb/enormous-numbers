import Order

/- The order comparison only needs the numeral wire. -/
namespace FinalPair
open Sixteen TreeColors ReturnLaw.Transfer
attribute [local irreducible] hundredSixthEntry hundredSeventhEntry ReturnLaw.first

theorem direct : A 16 > A 15 := by
  rw [index15, index16]
  unfold hundredSeventhEntry
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (priceAt (numeral hundredSixthEntry) (Nat.le_of_lt firstLarger))

#print axioms direct
end FinalPair
