def along (i : Axis) (f : Lamp) : Lamp :=
  fun s => ∀ t : Cell, (∀ j, j ≠ i → t j = s j) → ¬ f t
def dark (l : List Lamp) : Lamp := fun s => ∀ f ∈ l, ¬ f s
def wire (l : List Lamp) :=
  l ++ (masks l).map dark ++ axes.flatMap fun i => l.map (along i)
def layers (l : List Lamp) : Nat → List Lamp
  | 0 => l
  | n+1 => wire (layers l n)

def height := 4^(cards.length^2)
def start (i : Nat) : Cell := fun _ => numeral i
def schedule := (layers origins height).map fun f i => f (start i)
def total := memory (supply schedule)

noncomputable def ninetyNinthEntry := Tickets.total
