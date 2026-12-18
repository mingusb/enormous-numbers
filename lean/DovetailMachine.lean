import Init

namespace Dovetail

/-! An ordinary deterministic binary tape machine. A missing state halts.
The two lists are nearest-cell first. Empty space reads as zero. -/

inductive Action where
  | halt
  | go (write right : Bool) (target : Nat)
  deriving DecidableEq, Repr

abbrev Machine := List (Action × Action)

structure Job where
  code : Machine
  input : List Bool
  deriving DecidableEq, Repr

structure Head where
  state : Nat
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def Job.cost (p : Job) := p.code.length + p.input.length

def Action.legal (q : Nat) : Action → Prop
  | .halt => True
  | .go _ _ t => t < q

def Job.valid (p : Job) : Prop :=
  ∀ r ∈ p.code, r.1.legal p.code.length ∧ r.2.legal p.code.length

def start (p : Job) : Option Head := some ⟨0,[],p.input⟩

def instruction (m : Machine) (h : Head) : Action :=
  match m[h.state]? with
  | none => .halt
  | some (a,b) => if h.right.headD false then b else a

def step (m : Machine) : Option Head → Option Head
  | none => none
  | some h =>
    match instruction m h with
    | .halt => none
    | .go x true t => some ⟨t,x :: h.left,h.right.tail⟩
    | .go x false t => some ⟨t,h.left.tail,h.left.headD false :: x :: h.right.tail⟩

def run (p : Job) : Nat → Option Head
  | 0 => start p
  | t+1 => step p.code (run p t)

def Stops (p : Job) := ∃ t, run p t = none

end Dovetail
