def localTo (g : Gate) (k : Nat) := ∀ i j, g i j → i < k ∧ j < k
def allowed (l : List Gate) (i j : Nat) := ∃ g ∈ l, (∃ k, localTo g k) ∧ g i j
def exchange (i j x : Nat) := if x = i then j else if x = j then i else x
inductive reachable (l : List Gate) : Motion → Prop where
  | initial : reachable l id
  | move {f i j} : reachable l f → allowed l i j → reachable l (fun x => exchange i j (f x))
def exactList (l : List Gate) (a : List Motion) :=
  a.Nodup ∧ ∀ f, f ∈ a ↔ reachable l f
def order (l : List Gate) :=
  if h : ∃ a, exactList l a then (choose h).length else 0
