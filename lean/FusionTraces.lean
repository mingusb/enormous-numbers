import FusionBranch

namespace Fusion.Bridge
open Classical Canopy
noncomputable section

abbrev Two := Nat × Nat
abbrev Three := Nat × Two
abbrev Four := Nat × Three
abbrev Bare := Three ⊕ (Four ⊕ (Two ⊕ (Three ⊕ (Three ⊕ Two))))
abbrev Unary := Two ⊕ Four
abbrev Trace := Shape (Bin Bare) (Bin Unary) (Bin Unit) (Bin Empty)

def simple : Bare → Net
  | .inl (d,i,j) => .equal d i j
  | .inr (.inl (d,f,i,j)) => .apply d f i j
  | .inr (.inr (.inl (i,j))) => .after i j
  | .inr (.inr (.inr (.inl (i,j,k)))) => .sum i j k
  | .inr (.inr (.inr (.inr (.inl (i,j,k))))) => .product i j k
  | .inr (.inr (.inr (.inr (.inr (i,j))))) => .probe i j

def wrap : Unary → Net → Net
  | .inl (d,i) => .hide d i
  | .inr (d,i,j,k) => .access d i j k

def toTrace : Net → Trace :=
  Net.rec (motive := fun _ => Trace)
    (fun d i j => .atom (put (Sum.inl (d,i,j) : Bare)))
    (fun d f i j => .atom (put (Sum.inr (.inl (d,f,i,j)) : Bare)))
    (fun i j => .atom (put (Sum.inr (.inr (.inl (i,j))) : Bare)))
    (fun i j k => .atom (put (Sum.inr (.inr (.inr (.inl (i,j,k)))) : Bare)))
    (fun i j k => .atom (put (Sum.inr (.inr (.inr (.inr (.inl (i,j,k))))) : Bare)))
    (fun i j => .atom (put (Sum.inr (.inr (.inr (.inr (.inr (i,j))))) : Bare)))
    (fun _ _ p q => .bridge (put ()) p q)
    (fun d i _ p => .pendant (put (Sum.inl (d,i) : Unary)) p)
    (fun d i j k _ p => .pendant (put (Sum.inr (d,i,j,k) : Unary)) p)

def ofTrace : Trace → Net :=
  Shape.rec (motive := fun _ => Net) (fun a => simple (get Bare a))
    (fun a _ p => wrap (get Unary a) p)
    (fun _ _ _ => Net.deny)
    (fun a _ _ => Empty.elim (get Empty a))

theorem simpleTo (a : Bare) : toTrace (simple a) = .atom (put a) := by
  rcases a with h|h|h|h|h|h <;> rfl
theorem wrapTo (a : Unary) (p) : toTrace (wrap a p) = .pendant (put a) (toTrace p) := by
  cases a <;> rfl

theorem trace_round (t) : toTrace (ofTrace t) = t := by
  induction t with
  | atom a => exact (simpleTo _).trans (congrArg Shape.atom (put_forth a))
  | pendant a s h =>
    change toTrace (wrap (get Unary a) (ofTrace s)) = _
    rw [wrapTo,put_forth,h]
  | bridge a s t h u =>
    cases a
    change Shape.bridge (put ()) (toTrace (ofTrace s)) (toTrace (ofTrace t)) = _
    rw [h,u]
    rfl
  | spray a => exact (get Empty a).elim

theorem net_round (q) : ofTrace (toTrace q) = q := by
  induction q with
  | deny _ _ p q => exact congr (congrArg Net.deny p) q
  | hide d i _ ih => exact congrArg (Net.hide d i) ih
  | access d i j k _ ih => exact congrArg (Net.access d i j k) ih
  | _ => rfl

instance : Vessel Net where
  carrier := Trace
  put := toTrace
  get := ofTrace
  back := net_round
  forth := trace_round

end
end Fusion.Bridge
