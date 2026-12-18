import ClockPower

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

open TreeColors

theorem surveyGrows (h : Nat) : h < survey h :=
  priceStrict (numeral h) (Nat.le_refl _)

theorem firstLarger : hundredSixthEntry < first :=
  Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans Nat.lt_two_pow_self
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self firstBound))

theorem secondLarger : first < hundredSeventhEntry := surveyGrows first

theorem increases : hundredSixthEntry < hundredSeventhEntry :=
  Nat.lt_trans firstLarger secondLarger

end
end ReturnLaw.Transfer
