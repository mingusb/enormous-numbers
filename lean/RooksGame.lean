import RooksPieces

/-! A duel starts with two prices on the table. A player can
choose a continuation or place a card. Either move passes the turn.
At an inspection the player to move wins exactly when the test holds. -/
namespace Rooks
open Classical
noncomputable section


abbrev Table := Nat → Card

def push (x : Card) (h : Table) : Table
  | 0 => x
  | i+1 => h i

def start (i j : Nat) : Table := push (small.dot i) (fun _ => small.dot j)

inductive Game where
  | inspect (c : Check) (i j k : Nat)
  | choose (l r : Game)
  | place (g : Game)

def win : Game → Table → Prop
  | .inspect c i j k,h => c (h i) (h j) (h k)
  | .choose l r,h => ¬win l h ∨ ¬win r h
  | .place g,h => ∃ x, ¬win g (push x h)

def openings (m : Nat) :=
  checks.flatMap fun c => (List.range m).flatMap fun i =>
    (List.range m).flatMap fun j => (List.range m).map fun k => Game.inspect c i j k

def stock (m : Nat) : Nat → List Game
  | 0 => openings m
  | n+1 =>
    let g := stock m n
    g ++ g.flatMap (fun l => g.map (Game.choose l)) ++ (stock (m+1) n).map Game.place

def rounds := checks.length ^ 5

def challenges : List Grid := (stock 2 rounds).map fun g i j => win g (start i j)

def auction := packing (board challenges)

end
end Rooks
