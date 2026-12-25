def put (a b : Word) (x : Item) : Item :=
  (x.1,x.2.1 ++ a,x.2.2 ++ b)
def degree (x : Item) := x.2.1.length + 1 + x.2.2.length
def Apply (D : Book) (s t : Item) :=
  ∃ e ∈ D, ∃ a b, put a b e.1 = s ∧ put a b e.2 = t
abbrev Form := (Item → Int) → Int
def diff (s t : Item) : Form := fun f => f s - f t
