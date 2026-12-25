def swap (G : Group A) : Flip (double G) :=
  ⟨fun a => (a.2,a.1),fun _ => rfl,fun _ _ => rfl⟩
def sign (G : Group A) : Flip (double G) :=
  ⟨fun a => (a.1,G.neg a.2),fun _ => Prod.ext rfl (inverse G _),
    fun _ _ => Prod.ext rfl (distributes G ..)⟩
def lift (F : Flip G) : Flip (double G) :=
  ⟨fun a => (F.act a.1,F.act a.2),fun _ => Prod.ext (F.invol _) (F.invol _),
    fun _ _ => Prod.ext (F.linear ..) (F.linear ..)⟩

def possible (d m : Nat) := ∃ (A : Type) (G : Group A) (_ : System G d)
    (l : List A), lists l ∧ l.length = m
def least (d) := minimum (possible d)
def amount (n) := least (Signals.time n)
def sixtySixthEntry := Pairs.amount sixtyFifthEntry
