def enough (n : Nat) (b : Box) (k : Nat) :=
  ∃ p, learns n b p ∧ ∀ x t, flips (p x) t ≤ k
def score (n : Nat) (b : Box) (k : Nat) :=
  Size n b ∧ enough n b k ∧ ∀ j, enough n b j → k ≤ j
def worst (n) := peak (fun k => ∃ b, score n b k)
def fiftyFifthEntry := Revision.worst fiftyFourthEntry

def rule := test z (call x zero x) (test y x (dec x))
def counter (p e : Expr) : Box := ⟨p,e,routine,rule⟩
