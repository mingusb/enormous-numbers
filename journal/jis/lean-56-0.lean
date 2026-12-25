def atSlot (z b i : Nat) := z % (b*(i+1)+1)
structure Row where
  level : Nat
  start : Nat
  times : Nat
  out : Nat
abbrev Table := Nat → Row
def decode (z b : Nat) : Table := fun i =>
  ⟨atSlot z b (4*i),atSlot z b (4*i+1),
   atSlot z b (4*i+2),atSlot z b (4*i+3)⟩
