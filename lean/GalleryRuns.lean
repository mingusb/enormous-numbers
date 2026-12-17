import Init

/-! A scoreboard specifies which pairs of rising and falling
subsequences may end at the same entry of a word of distinct scores.
A single score has made no steps in either direction. -/

namespace Galleries
open Classical
noncomputable section

abbrev Cell := Nat × Nat
abbrev Board := Cell → Prop
abbrev Score := Nat → Nat

def lower (B : Board) :=
  ∀ {a b i j : Nat}, B (i,j) → a ≤ i → b ≤ j → B (a,b)

def bounded (B : Board) := ∃ t, ∀ c, B c → c.1 < t ∧ c.2 < t
def diagram (B : Board) := lower B ∧ bounded B

inductive path (f : Score) (r : Nat → Nat → Prop) : Nat → Nat → Prop
  | start (i) : path f r i 0
  | step {i j k} : path f r i k → i < j → r (f i) (f j) → path f r j (k+1)

def rising (f : Score) := path f (fun x y => x < y)
def falling (f : Score) := path f (fun x y => y < x)

def play (B : Board) (f : Score) (n : Nat) :=
  (∀ i j, i < j → j < n → f i ≠ f j) ∧
  ∀ i, i < n → ∀ a b, rising f i a → falling f i b → B (a,b)

def lists (B : Board) (l : List Cell) :=
  l.Nodup ∧ ∀ c, c ∈ l ↔ B c

def attained (B : Board) (n : Nat) :=
  (∃ f, play B f n) ∧ ∀ f m, play B f m → m ≤ n

end
end Galleries
