def bounded (f : Catalogue) := ∃ b, ∀ i, f i → i < b
def listed (book : List Catalogue) (i : Nat) :=
  ∃ f ∈ book, bounded f ∧ f i
inductive Plan where
  | single
  | fuse (l r : Plan)
def files : Plan → Nat
  | .single => 1
  | .fuse l r => files l + files r
def copies : Plan → Nat
  | .single => 0
  | .fuse l r => copies l + copies r + (files l + files r)
def feasible (book : List Catalogue) (n : Nat) :=
  ∃ a : List Nat, a.Nodup ∧ (∀ i, i ∈ a ↔ listed book i) ∧
    (a = [] ∧ n = 0 ∨ ∃ t, files t = a.length ∧ copies t = n)
def minimum (book : List Catalogue) :=
  if h : ∃ n, feasible book n ∧ ∀ m, feasible book m → n ≤ m then choose h else 0
