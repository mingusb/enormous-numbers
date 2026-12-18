import FusionAtoms

/-! A deterministic version of binary coagulation. Multiplicities are
retained. The two reagents play different roles. Every ordered pair can
produce one copy of the product in each reaction channel. -/

namespace Fusion
open Classical
noncomputable section

abbrev Medium := List Reaction

def pulse (d : Medium) (c : List Particle) : List Particle :=
  c ++ c.flatMap fun f => c.flatMap fun g => d.map fun r => r f g

def cloud (d : Medium) (u v : Rate) : Nat → List Particle
  | 0 => [one (fixed u), one (fixed v)]
  | i+1 => pulse d (cloud d u v i)

def amount (a : Particle) (i : Nat) : Nat :=
  if h : ∃ f : Rate, fixed f = a [] then choose h i else 0

def yieldAt (c : List Particle) (i : Nat) := (c.map fun a => amount a i).sum

def joint (d : Medium) (u v : Rate) : Rate :=
  fun n => 2^(n+1 + yieldAt (cloud d u v n) n)

/-- At size k+2 include every ordered split into two positive sizes.
Index k denotes groups of size k+1. -/
def collect (k : Nat) (g : Nat → Rate) : Rate :=
  fun n => ((List.range (k+1)).map fun i => g i n).sum

def population (d : Medium) : Nat → Rate
  | 0 => Nat.succ
  | k+1 => collect k fun i =>
      if _h : i ≤ k then joint d (population d i) (population d (k-i)) else id
termination_by i => i

/-- Give each ordered channel pair a switch. The number of switch
patterns determines the first experiment. Use its total as the
index and the exposure for a second experiment. -/
def patterns (d : Medium) := 2 ^ (d.length * d.length)
def runAt (d : Medium) (n : Nat) := population d n n
def volume (d : Medium) := runAt d (runAt d (patterns d))

end
end Fusion
