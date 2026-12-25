def row : Nat → Line
  | 0 => starts
  | n+1 => spawn (row n)
def heat (t : Nat) := total (row t)
def pulse : Nat → Nat
  | 0 => 0
  | k+1 => heat (pulse k)
def capacitor : Nat := pulse 64

noncomputable def ninetySecondEntry : Nat := Kinetic.capacitor
