import CanopyDescent

/-! The type of the progressing objects is itself a parameter.
An operation at one level is a single argument at the next.
Pointwise branching joins a countable family at every level. -/

namespace Canopy
noncomputable section

def Tier : Nat → Type
  | 0 => Tree
  | n+1 => Tier n → Tier n

def fan : (d : Nat) → (Nat → Tier d) → Tier d
  | 0, s => Tree.fork s
  | d+1, s => fun x => fan d (fun i => s i x)

def idle : (d : Nat) → Tier d
  | 0 => Tree.tip
  | _+1 => id

def gauge : (d : Nat) → Tier d → Tree
  | 0, t => t
  | d+1, f => gauge d (f (idle d))

def march (d : Nat) (f : Tier (d+1)) (x : Tier d) (t : Tree) : Tier d :=
  Tree.rec (motive := fun _ => Tier d)
    (f x) (fun _ r => f (fan d (ahead x r))) t

def orbit (d : Nat) (f : Tier (d+1)) (x : Tier d) : Nat → Tier d
  | 0 => f x
  | i+1 =>
    let y := orbit d f x i
    march d f y (gauge d y)

def raise (d : Nat) : Tier (d+2) :=
  fun f x => fan d (orbit d f x)

abbrev Jump := Tree → Tree

def start (u : Jump) : (d : Nat) → Tier (d+1)
  | 0 => u
  | d+1 => raise d

def useAt (u : Jump) (x : Tree) : (d : Nat) → Tier d → Tree
  | 0, t => t
  | 1, f => f x
  | d+2, f => useAt u x (d+1) (f (start u d))

def level (u : Jump) (x : Tree) (d : Nat) :=
  useAt u x (d+1) (start u d)

def crown (u : Jump) (x : Tree) := Tree.fork (level u x)

end
end Canopy
