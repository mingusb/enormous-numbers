import DovetailMachine

namespace Dovetail

/-! Round n+1 admits exactly the jobs of cost n. Within a round, slots
are ordered by admission time. A halted slot stays in place. -/

def pairs {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

def words {α : Type _} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x => (words xs n).map fun w => x :: w

def bits := [false,true]

def actions (q : Nat) : List Action :=
  .halt :: (List.range q).flatMap fun t =>
    (pairs bits bits).map fun p => .go p.1 p.2 t

def tables (q : Nat) : List Machine := words (pairs (actions q) (actions q)) q

def batch (n : Nat) : List Job :=
  (List.range (n+1)).flatMap fun q =>
    (tables q).flatMap fun m => (words bits (n-q)).map fun w => ⟨m,w⟩

def roster : Nat → List Job
  | 0 => []
  | r+1 => roster r ++ batch r

abbrev Lane := Job × Option Head

def fresh (p : Job) : Lane := (p,start p)
def tick (l : Lane) : Lane := (l.1,step l.1.code l.2)

def round : Nat → List Lane
  | 0 => []
  | r+1 => (round r ++ (batch r).map fresh).map tick

def flags (r : Nat) : List Bool := (round r).map fun l => l.2.isNone

/-- The newest row occupies the low bits. Within it, the oldest jobs
come first, keeping the bit address of an admitted job fixed. -/
def trace : Nat → List Bool
  | 0 => []
  | r+1 => flags (r+1) ++ trace r

def pack : List Bool → Nat
  | [] => 0
  | b :: tail => 2 * pack tail + b.toNat

def output (r : Nat) := pack (trace r)
def address (p : Job) := (roster (p.cost+1)).idxOf p

end Dovetail
