inductive Reader
  | endHere
  | ask (child : Nat → Reader)
def many (t : Reader) : Nat → Reader
  | 0 => endHere
  | k+1 => append (many t k) t
def one := ask (fun _ => endHere)
def grow (t : Reader) := ask (fun a => many t (a+1))
def diag (t : Reader) := ask (fun a => repeatOp grow a t)
def block := diag (diag one)
