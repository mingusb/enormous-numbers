def score (m : Nat) (d : Int) (H A : Table) :=
  total m (fun x => gain m d (H x) (A x))
def Compressed (H : Table) (r : Nat) :=
  ∃ (d : Int) (l : List Row) (A : Table), 0 < d ∧ l.length ≤ r ∧
    (∀ x, Span l (A x)) ∧ ∀ m, 3 * (dim m * d)^2 ≤ 4 * score m d H A
def Enough (n r : Nat) := ∀ f, Allowed n f → Compressed (signal f) r
def width (n : Nat) := minimum (Enough n)
def fortiethEntry := Modes.width thirtyNinthEntry
