def legal (T : Table) (i : Nat) : Row → Prop
  | ⟨_,s,0,u⟩ => s ≤ u
  | ⟨0,s,k+1,u⟩ => ∃ j < i, ∃ v, T j = ⟨0,s,k,v⟩ ∧ v+v ≤ u
  | ⟨d+1,s,k+1,u⟩ => ∃ j < i, ∃ l < i, ∃ v w,
      T j = ⟨d+1,s,k,v⟩ ∧ T l = ⟨d,v,v+1,w⟩ ∧ w ≤ u
def sound (T : Table) (m : Nat) := ∀ i, i < m → legal T i (T i)
def certifies (n z : Nat) := ∃ b ≤ z, ∃ i ≤ z,
  sound (decode z b) (i+1) ∧ ∃ u, decode z b i = ⟨n,n,1,u⟩
def bits (n) := minimum (fun k => ∃ z, z < 2^k ∧ certifies n z)
def fiftySixthEntry := Register.bits fiftyFifthEntry
