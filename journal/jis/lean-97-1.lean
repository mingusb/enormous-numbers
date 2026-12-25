def backwards (r : Rel) : Rel := fun x y => r y x
def outside (r : Rel) : Rel := fun x y => ¬ r x y
def meet (r s : Rel) : Rel := fun x y => r x y ∧ s x y
def through (r s : Rel) : Rel := fun x y => ∃ z, r x z ∧ s z y
def build : Nat → List Rel
  | 0 => operations
  | n+1 =>
    let b := build n
    b ++ b.map backwards ++ b.map outside ++
      b.flatMap (fun r => b.flatMap fun s => [meet r s,through r s])
def budget := operations.length ^ (2 * operations.length)
def authorizations : List Gate :=
  (build budget).map fun r i j => r (natural i) (natural j)
def total := order authorizations

noncomputable def ninetySeventhEntry := Locks.total
