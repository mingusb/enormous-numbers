def mass (D : List A) : Nat → (List A → Prop) → Nat
  | 0,P => if P [] then 1 else 0
  | n+1,P => sum D (fun x => mass D n (fun l => P (x::l)))

def needed (n : Nat) := minimum (Enough n)
def nineteenthEntry := Suite.needed eighteenthEntry
