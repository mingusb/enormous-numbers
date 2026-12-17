import DistancesSheet

namespace Distances
open Classical
noncomputable section

abbrev Table := Nat → Row
abbrev Position := Nat × Column
abbrev Pair := Position × Position

def extend (a : Table) (r : Row) : Table
  | 0 => r
  | i+1 => a i

def legal (m : Nat) (p : Position) := p.1 < m ∧ p.2 ∈ columns

def read (a : Table) (p : Position) := p.2 (a p.1)

def matrix (m : Nat) (a : Table) (p : Pair) :=
  legal m p.1 ∧ legal m p.2 ∧ read a p.1 = read a p.2

def Print : Nat → Type 5
  | 0 => Pair → Prop
  | h+1 => Print h → Prop

def impression (m : Nat) (a : Table) : (h : Nat) → Print h
  | 0 => matrix m a
  | h+1 => fun t => ∃ r, impression (m+1) (extend a r) h = t

def layers := (List.range columns.length).foldl (fun x i => x*(i+1)) 1

def pattern : Pattern :=
  fun i j => impression 1 (fun _ => origin i) layers = impression 1 (fun _ => origin j) layers

def palette := chromatic pattern

end
end Distances
