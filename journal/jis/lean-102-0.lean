abbrev Net := Nat → Nat → Bool
def legal (r : Net) :=
  (∀ i, r i i = false) ∧ (∀ i j, r i j = r j i) ∧
  ∀ i j k, r i j = true → r i k = true → r j k = false
def arcs (r : Net) : List Nat → List Nat → Nat
  | [], _ => 0
  | i::l, b => (b.filter (r i)).length + arcs r l b
def wires (r : Net) (l : List Nat) := arcs r l l / 2
def attainable (P : Nat → Prop) (m : Nat) :=
  ∃ l r, l.Nodup ∧ (∀ i ∈ l, P i) ∧ legal r ∧ wires r l = m
def capacity (P : Nat → Prop) :=
  if h : ∃ m, attainable P m ∧ ∀ t, attainable P t → t ≤ m
  then choose h else 0

def move (d : Direction) (x y : Office) :=
  (∀ i, some i ≠ d → x.slot i = y.slot i) ∧ (none ≠ d → x.tray = y.tray)
def hits (l : List Test) (c : List Test) (d : Direction) (s t : Office) :=
  move d s t ∧ read l t = c
