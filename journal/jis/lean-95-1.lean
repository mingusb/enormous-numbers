def win : Game → Table → Prop
  | .inspect c i j k,h => c (h i) (h j) (h k)
  | .choose l r,h => ¬win l h ∨ ¬win r h
  | .place g,h => ∃ x, ¬win g (push x h)
def stock (m : Nat) : Nat → List Game
  | 0 => openings m
  | n+1 =>
    let g := stock m n
    g ++ g.flatMap (fun l => g.map (Game.choose l)) ++ (stock (m+1) n).map Game.place
def rounds := checks.length ^ 5
def challenges : List Grid := (stock 2 rounds).map fun g i j => win g (start i j)
def auction := packing (board challenges)

noncomputable def ninetyFifthEntry := Rooks.auction
