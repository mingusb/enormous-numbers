import Init

namespace ReturnLaw

abbrev Tape := List Bool
abbrev Ticket := List Tape

def words : Nat → List Tape
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def heads : Tape → Nat
  | [] => 0
  | b :: bs => b.toNat + heads bs

def home (w : Tape) (i : Nat) : Bool :=
  decide (heads (w.take (2 * i)) = i)

def report (n : Nat) (w : Tape) : Tape :=
  (List.range n).map fun i => home w (i+1)

def pool : List Nat → List Ticket
  | [] => [[]]
  | n :: ns =>
    (words (2*n)).flatMap fun w => (pool ns).map (report n w :: ·)

def hits {α : Type} (xs : List α) (q : α → Bool) : Nat :=
  (xs.filter q).length

def Exact {α : Type} (xs ys : List α) : Prop :=
  0 < ys.length ∧ ∀ q : α → Bool, hits xs q * ys.length = hits ys q * xs.length

def Feasible (ns : List Nat) (m : Nat) : Prop :=
  ∃ ys, Exact (pool ns) ys ∧ ys.length = m

noncomputable def price (ns : List Nat) : Nat := by
  classical
  exact ((List.range ((pool ns).length + 1)).find? fun m =>
    decide (Feasible ns m)).getD 0

end ReturnLaw
