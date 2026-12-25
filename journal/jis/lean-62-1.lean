def lamp (x : Point) : Site → Site := fun s =>
  (s.1,if s.1 = x then !s.2 else s.2)
def out (rigid : Bool) (i : Nat) : Point → Point :=
  if rigid then up (List.cons i) ∘ down inflate else up (List.cons i)
def back (rigid : Bool) (i : Nat) : Point → Point :=
  if rigid then up inflate ∘ down (List.cons i) else down (List.cons i)
def reaches (b) (w) (k) :=
  ∃ l, l.length = k ∧ play b l = lamp (w,0)
def price (b w) := minimum (reaches b w)
def goal (n : Nat) := List.replicate (n+1) (n+1)
def expense (n) := price true (goal n)
def sixtySecondEntry := Lamps.expense sixtyFirstEntry
