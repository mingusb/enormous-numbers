def switchAt (z : Tape) (i : Nat) : Tape :=
  fun j => if i = j then !(z j) else z j
def localTest (p : Test) :=
  ∀ z, ∃ n, ∀ w, agrees n z w → (p z ↔ p w)
def labels (p : Test) (z : Tape) (i : Nat) :=
  ¬(p (switchAt z i) ↔ p z)
def realizes (C : Test → Prop) (r : Nat → Prop) :=
  ∃ (p : Test) (z : Tape), C p ∧ localTest p ∧ ∀ i, r i ↔ labels p z i
def shattered (C : Test → Prop) (n : Nat) :=
  ∃ s : Nat → Nat, (∀ i j, i < n → j < n → s i = s j → i = j) ∧
    ∀ b : Tape, ∃ r, realizes C r ∧ ∀ i, i < n → (r (s i) ↔ b i = true)
