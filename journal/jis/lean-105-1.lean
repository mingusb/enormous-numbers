def collect (k : Nat) (g : Nat → Rate) : Rate :=
  fun n => ((List.range (k+1)).map fun i => g i n).sum
def population (d : Medium) : Nat → Rate
  | 0 => Nat.succ
  | k+1 => collect k fun i =>
      if _h : i ≤ k then joint d (population d i) (population d (k-i)) else id
termination_by i => i
def patterns (d : Medium) := 2 ^ (d.length * d.length)
def runAt (d : Medium) (n : Nat) := population d n n
def volume (d : Medium) := runAt d (runAt d (patterns d))

def amountOfMatter := volume medium

noncomputable def hundredFifthEntry : Nat := Fusion.amountOfMatter
