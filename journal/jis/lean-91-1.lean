def Level : Nat → Type
  | 0 => Rate
  | k+1 => Level k → Level k
def unite : (k : Nat) → (Nat → Level k) → Level k
  | 0 => Relative.cap
  | k+1 => fun a x => unite k (fun i => a i x)
def rise (k) : Level (k+2) :=
  fun (F : Level (k+1)) (x : Level k) => unite k (fun i => repeatOp F i x)

def run := Levels.control91 price Scales.run
