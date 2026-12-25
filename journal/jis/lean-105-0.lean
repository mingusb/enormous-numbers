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
