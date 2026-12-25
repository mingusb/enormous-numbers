inductive Made (G : Sheet → Prop) : {d : Nat} → Poly d → Prop
  | nil {d : Nat} : Made G (d:=d) (fun _ => false)
  | gen {d : Nat} {p : Poly d} : G ⟨d,p⟩ → Made G p
  | add {d : Nat} {p q : Poly d} : Made G p → Made G q → Made G (Ideals.add p q)
  | mul {d : Nat} {p : Poly d} (a) : Made G p → Made G (shift a p)
  | move {d e : Nat} {p : Poly d} {f : Fin d → Fin e} :
      Injects f → Made G p → Made G (rename f p)
def Play (n k) (s : Nat → Sheet) :=
  ∀ i, i < k → Bounds (n+i) (s i) ∧ ¬Made (Old s i) (s i).2
def run (n) := peak (fun k => ∃ s, Play n k s)
def fortySecondEntry := Relabel.run fortyFirstEntry
