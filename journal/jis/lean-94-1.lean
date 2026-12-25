def wire (l : List Box) :=
  l ++ common (ports l) ++ (l.flatMap socket ++ l.flatMap feedback) ++
    l.flatMap (fun a => l.flatMap fun b => serial a b ++ fork a b)
def rack : Nat → List Box
  | 0 => fixed ++ common bases
  | n+1 => wire (rack n)
def limit := fixed.length * fixed.length * fixed.length
def output (f : Link time flag) : Stream :=
  fun i => decide (∃ Y, (f Y (ULift.up i)).down)
def bank : Bank := fun p =>
  ∃ f : Link time flag, (⟨time,flag,f⟩ : Box) ∈ rack limit ∧ p = output f
def demand := order bank

noncomputable def ninetyFourthEntry : Nat := Harmonics.demand
