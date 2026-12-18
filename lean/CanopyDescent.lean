import CanopyPorts

/-! Turn one network into an entire branching descent. Each
accessible point contributes its full predecessor tree. At a fork
the possible step from x to x+1 has priority. Every other edge is
present too, including ones a finite traversal never gets to see. -/

namespace Canopy
open Classical
noncomputable section

def ahead {α : Type} (a : α) (s : Nat → α) : Nat → α
  | 0 => a
  | i+1 => s i

def chosen (x : Nat) := ahead (x+1) id

def unfoldAt {r : Edge} {x : Nat} (a : Acc r x) : Tree :=
  Acc.rec (motive := fun _ _ => Tree) (fun y _ f => .fork fun i =>
    if h : r (chosen y i) y then f (chosen y i) h else .tip) a

def descend (r : Edge) (x : Nat) : Tree :=
  if a : Acc r x then unfoldAt a else .tip

def forest (u : Scale) (e : Nat) : Tree :=
  .fork fun p => .fork (descend (edges u (plug e) p))

def reflect (b : Scale) (t : Tree) : Tree :=
  .fork (ahead t (forest (run b t)))

end
end Canopy
