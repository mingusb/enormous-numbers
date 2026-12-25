def test {A : Type u} (f g : A → Spin) (i j : Site) : Energy :=
  fun s => low fun z => miss (s i) (f z) + miss (s j) (g z)
def relax (i : Site) (p : Energy) : Energy := fun s => low fun x => p (drift i s x)
def add (p q : Energy) : Energy := fun s => p s + q s
def cut (p q : Energy) : Energy := fun s => p s - q s
def extend (l : List Energy) : List Energy :=
  l ++ sites.flatMap (fun i => l.map (relax i)) ++
    l.flatMap fun p => l.flatMap fun q => [add p q,cut p q]
def nest (seed : List Energy) : Nat → List Energy
  | 0 => seed
  | d+1 => extend (nest seed d)

def depth := 2 ^ seed.length
def catalogues := (nest seed depth).map fun p n => p (fun _ => file n) = 0
def total := minimum catalogues

noncomputable def ninetyEighthEntry := Bindery.total
