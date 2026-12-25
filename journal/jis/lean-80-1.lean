def breaks (f : Rate) (n h : Nat) :=
  ∃ a b c, Spectrum f n (a+b+c) ∧ loses [h,a,b,c]
def cold (f : Rate) (n h : Nat) : Prop :=
  ¬breaks f n h ∧ ∀ j, (w : j < h) → ¬cold f n j
termination_by h
def balance (f n) := minimum (cold f n)
def run (n : Nat) := repeatOp balance n Clocks.run n
