def matchesAt : (d : Nat) → Bool → Rel (Plan d)
  | 0,_ => fun a b : Nat => a ≤ b
  | d+1,u => answer u (tag (matchesAt d (!u)))
def allowed : (d : Nat) → Nat → Plan d → Prop
  | 0,t => fun x : Nat => x ≤ t
  | d+1,t => fun l : List (Bool × Plan d) =>
      l ≠ [] ∧ l.length ≤ t ∧ ∀ a ∈ l, allowed d t a.2
def run (n) := record (matchesAt (n+1) true) (fun i => allowed (n+1) (n+i))
def fiftySecondEntry := Plans.run fiftyFirstEntry
