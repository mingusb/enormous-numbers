def algebra : Nat → Column → Prop
  | 0 => span (fun p => p ∈ atoms ∨ ∃ a ∈ generators, p = valid a)
  | k+1 => span (generatorsAt (k+1) (algebra k))
def rounds := 2 ^ (atoms.length + generators.length)
def panel (p : Test) :=
  ∃ q, algebra rounds q ∧ p = fun z => ∃ M : Type 2, q M z []
def capacity := dimension panel

noncomputable def ninetyThirdEntry : Nat := Census.capacity
