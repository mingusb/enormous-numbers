structure Graph where
  V : Type
  edge : V → V → Prop
def line (G : Graph) : Graph where
  V := {x : G.V × G.V // G.edge x.1 x.2}
  edge x y := x.val.2 = y.val.1
def chain (N : Nat) : Graph := ⟨Fin N, fun i j => i.val < j.val⟩
