inductive Makes (D : Book) (b : Nat) : Form → Prop
  | zero : Makes D b (fun _ => 0)
  | atom {s t} : Apply D s t → degree s ≤ b → degree t ≤ b → Makes D b (diff s t)
  | lin {u v} (c : Int) : Makes D b u → Makes D b v → Makes D b (fun f => c*u f + v f)
def Fits (n) (D : Book) (p : Equation) :=
  D.length ≤ 6*n+4 ∧ ∀ e ∈ p::D, Small n e.1 ∧ Small n e.2
def First (n) (D : Book) (p : Equation) (b) :=
  Fits n D p ∧ Makes D b (diff p.1 p.2) ∧
    ∀ i, Makes D i (diff p.1 p.2) → b ≤ i
def width (n) := peak (fun b => ∃ D p, First n D p b)
def fortyThirdEntry := Identity.width fortySecondEntry
