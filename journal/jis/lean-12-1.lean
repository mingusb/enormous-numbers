def Model (n : Nat) (p e : Expr) (m : Nat) :=
  ∃ (b : Base (Fin m)) (R : Facts (Fin m)), Laws b ∧ Fixed b p R ∧
    ∃ x y, Num b n x ∧ Holds b R e x b.z b.z y
def Score (n : Nat) (p e : Expr) (m : Nat) :=
  cost p + cost e ≤ n ∧ Model n p e m ∧ ∀ k, Model n p e k → m ≤ k
def best (n : Nat) := peak (fun m => ∃ p e, Score n p e m)
def twelfthEntry := Table.best eleventhEntry
