def complete (f n k) := ∀ a b r, request f n a b r → ∀ t, k ≤ t → ways a b r t
def threshold (f n) := minimum (complete f n)

def amplify (T : Rule) : Rule :=
  fun U f n => repeatOp T (f n+1) U f n

def run := Levels.control82 threshold Ports.run
