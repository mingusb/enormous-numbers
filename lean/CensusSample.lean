import Init

/-! A family of subsets obtained from the effects of single-coordinate
changes on binary observations.  Samples are injections of initial segments,
so shattering cannot count a repeated observation twice. -/
namespace Census
open Classical
noncomputable section

abbrev Tape := Nat → Bool
abbrev Test := Tape → Prop
def switchAt (z : Tape) (i : Nat) : Tape :=
  fun j => if i = j then !(z j) else z j

def agrees (n : Nat) (z w : Tape) := ∀ i, i < n → z i = w i

def localTest (p : Test) :=
  ∀ z, ∃ n, ∀ w, agrees n z w → (p z ↔ p w)

def labels (p : Test) (z : Tape) (i : Nat) :=
  ¬(p (switchAt z i) ↔ p z)

def realizes (C : Test → Prop) (r : Nat → Prop) :=
  ∃ (p : Test) (z : Tape), C p ∧ localTest p ∧ ∀ i, r i ↔ labels p z i

def shattered (C : Test → Prop) (n : Nat) :=
  ∃ s : Nat → Nat, (∀ i j, i < n → j < n → s i = s j → i = j) ∧
    ∀ b : Tape, ∃ r, realizes C r ∧ ∀ i, i < n → (r (s i) ↔ b i = true)

def dimension (C : Test → Prop) :=
  if h : ∃ n, shattered C n ∧ ∀ m, shattered C m → m ≤ n
  then choose h else 0

end
end Census
