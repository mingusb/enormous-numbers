def controller (a : Nat) : Operator → Operator :=
  descendTypes a a (church a a)
def amplify (f : Rate) (n : Nat) := controller (f n) diagonal f n
def thirdEntry := amplify (diagonal mask) (2^512)
