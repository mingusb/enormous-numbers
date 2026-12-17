import KineticKinds

namespace TreeColors.Bracket
noncomputable section

def insert (f : Rate) (g : Nat → Rate) : Nat → Rate
  | 0 => f
  | n+1 => g n

end
end TreeColors.Bracket
