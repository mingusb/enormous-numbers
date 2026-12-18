import CanopyThreshold
import CanopyReturn

/-! On the last traversal every subtree supplies a new payment
rule. Before using that rule, perform the whole construction again
with the rule as its leaf value. This recursion decreases along
the guide tree, even though the new trees need not be smaller. -/

namespace Canopy
noncomputable section

def invest (b : Scale) : Tree → Scale :=
  Tree.rec (motive := fun _ => Scale) b
    (fun _ f => visit (fun i => finish (f i)))

def reserve := invest fuel (core fuel)

def value := finish reserve (reserve 0)

end
end Canopy
