def Label (r : Nat) (C : Paint) (f : Rate) := C (chunk r f)
def Rule (r : Nat) (C : Paint) (f : Rate) (I : Nat → Prop) (x y : Rate) :=
  (Label r C (f ∘ x) = Label r C (f ∘ y)) ↔
    ∀ i, i < r → I i → x i = y i
def Found (n r N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ f (demand n r f - 1) < N ∧
    ∃ I, ∀ x y, Increases x → Increases y →
      x (r-1) < demand n r f → y (r-1) < demand n r f → Rule r C f I x y
