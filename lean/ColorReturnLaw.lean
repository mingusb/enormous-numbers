import ReturnBase
import ClockBasis

namespace ReturnLaw
noncomputable section

/-- Give each network output its own walk, even when two lengths agree. -/
def survey (height : Nat) : Nat :=
  price (Clock.lengths Clock.palette height)

/-- A depth for each unsigned 64-bit word. -/
def first := survey (2^64)

end
end ReturnLaw

namespace TreeColors

/-- Give the second network one level per ticket of a minimum first sample. -/
noncomputable def hundredSeventhEntry : Nat := ReturnLaw.survey ReturnLaw.first

end TreeColors
