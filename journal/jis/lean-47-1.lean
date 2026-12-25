def reset (n t : Nat) :=
  0 < t ∧ invisible n (pair t).1 ∧ invisible n ((pair t).2 - 1)
def wait (n : Nat) := minimum (reset n)
def fortySeventhEntry := Dial.wait fortySixthEntry
