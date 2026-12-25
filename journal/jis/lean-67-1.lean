def found (n k N) (C : Ramsey.Paint) :=
  ∃ l : Word, l.Pairwise (· > ·) ∧ (∀ a ∈ l, a < N) ∧ long n k l ∧
    ∃ I, canonical k I C l
def avoids (n k N) := ∃ C, ¬found n k N C
def endPoint (n k) := peak (avoids n k)
def sixtySeventhEntry := Positions.endPoint sixtySixthEntry sixtySixthEntry
def sig (U : Collection) (f : Nat → A) := fun g : Nat → A => U (fun t => f t = g t)
def row (C : Word → A) (w : Word) := fun t => C (t::w)
def steady (U : Collection) (C : Word → A) (w) := ∃ y, U (fun t => row C w t = y)
