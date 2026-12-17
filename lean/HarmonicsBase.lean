import Init

/-! A binary linear recurrence is specified by the positions tapped
inside its memory window. A repeated wire cancels under XOR. -/
namespace Harmonics
open Classical
noncomputable section

abbrev Stream := Nat → Bool
abbrev Bank := Stream → Prop

def mix (p : Stream) (i : Nat) : List Nat → Bool
  | [] => false
  | j :: js => xor (p (i+j)) (mix p i js)

def inside (k : Nat) (taps : List Nat) := ∀ j ∈ taps, j < k

def plays (p : Stream) (k : Nat) (taps : List Nat) :=
  ∀ i, p (i+k) = mix p i taps

def linear (p : Stream) := ∃ k t, inside k t ∧ plays p k t

/-- Different initial contents, one feedback rule for all outputs. -/
def score (B : Bank) (k : Nat) :=
  ∃ t, inside k t ∧ ∀ p, B p → linear p → plays p k t

def order (B : Bank) :=
  if h : ∃ k, score B k ∧ ∀ j, score B j → k ≤ j then
    choose h
  else 0

end
end Harmonics
