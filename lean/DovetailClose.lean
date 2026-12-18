import DovetailRounds

namespace Dovetail

/-! The stopping rule is a mathematical integer. The bounded search
backs up from any witness of halting to the first halt. Its answer
is independent of which witness is selected. -/

def rewind (p : Job) : Nat → Nat
  | 0 => 0
  | t+1 => if (run p t).isNone then rewind p t else t+1

open Classical
noncomputable section

def delay (p : Job) : Nat :=
  if h : Stops p then rewind p (choose h) else 0

def latest : List Job → Nat
  | [] => 0
  | p :: ps => max (p.cost + delay p) (latest ps)

/-- Admit the protected prefix and wait for its last actual halt. -/
def finish (width : Nat) := max width (latest (roster width))

def record (width : Nat) := output (finish width)

end

end Dovetail
