def refine (l : List Test) : List Test :=
  l ++ (none :: slots.map some).flatMap fun d =>
    (sublists l).flatMap fun c =>
      [(fun s => ∃ t, hits l c d s t),
       (fun s => ∃ t u, t ≠ u ∧ hits l c d s t ∧ hits l c d s u)]
def tests : Nat → List Test
  | 0 => checks
  | n+1 => refine (tests n)
def hue (k : Nat) (s : Office) := read (tests k) s
def rounds := 2^(2^18)
def eligible (i : Nat) := ∃ m, ∀ j, hue rounds (start j) = hue rounds (start i) → j < m
def total := capacity eligible

noncomputable def hundredSecondEntry := Exchanges.total
