inductive mix (m : Nat) : Seq → Prop
  | empty : mix m (fun _ => 0)
  | one {p : Nat} {f : Seq} (pos : 0 < p) (cycle : ∀ i, f (i+p) = f i) : mix m (meter m p f)
  | add {f g} : mix m f → mix m g → mix m (fun j => f j + g j)
  | times {f} (a : Nat) : mix m f → mix m (fun j => a * f j)
def enough (m b : Nat) :=
  ∀ E, mix m E → 0 < E 0 → ∃ j, j ≤ m ∧ 2^(j+1) ≤ b ∧ m*loss E j < E 0
def required (m) := minimum (enough m)
def cost (n) := required (Signals.time n)
def sixtyNinthEntry := Wave.cost sixtyEighthEntry
