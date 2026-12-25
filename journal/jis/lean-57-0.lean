abbrev Paint := List Nat → Nat
def batch (d k : Nat) (l : List Nat) :=
  l.Nodup ∧ k ≤ l.length ∧ ∀ x ∈ l, x < d
def apart (l r : List Nat) := ∀ x ∈ l, x ∉ r
def assigns (d k m : Nat) (C : Paint) :=
  (∀ l, batch d k l → C l < m) ∧
  ∀ l r, batch d k l → batch d k r → apart l r → C l ≠ C r
def count (d k) := minimum (fun m => ∃ C, assigns d k m C)
def price (n) := count (Suite.horizon n) (Suite.horizon n / 3)
def fiftySeventhEntry := Channels.price fiftySixthEntry
