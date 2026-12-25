def hits {α : Type} (xs : List α) (q : α → Bool) : Nat :=
  (xs.filter q).length
def Exact {α : Type} (xs ys : List α) : Prop :=
  0 < ys.length ∧ ∀ q : α → Bool, hits xs q * ys.length = hits ys q * xs.length
def Feasible (ns : List Nat) (m : Nat) : Prop :=
  ∃ ys, Exact (pool ns) ys ∧ ys.length = m
noncomputable def price (ns : List Nat) : Nat := by
  classical
  exact ((List.range ((pool ns).length + 1)).find? fun m =>
    decide (Feasible ns m)).getD 0

def survey (height : Nat) : Nat :=
  price (Clock.lengths Clock.palette height)
def first := survey (2^64)
noncomputable def hundredSeventhEntry : Nat := ReturnLaw.survey ReturnLaw.first
