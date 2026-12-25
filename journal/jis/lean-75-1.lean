def valid (O n) (f : Rate) :=
  Increases f ∧ ∀ b, Size n b → same (test O n b) f
def least (O n) := minimum (fun k => ∃ f, valid O n f ∧ f 1 = k)
def series : Nat → Rate
  | 0 => id
  | j+1 => least (series j)
def result (n : Nat) := series (n+1) n
def seventyFifthEntry := Echo.result seventyFourthEntry
