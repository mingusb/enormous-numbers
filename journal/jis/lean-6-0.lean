inductive Plant where
  | root (label : Nat) (children : List Plant)
deriving Inhabited
inductive Fits : Plant → Plant → Prop
  | dive {a b u v} : b ∈ v → Fits a b → Fits a (root u v)
  | meet {a b u v} : a ≤ b → Embeds Fits u v → Fits (root a u) (root b v)
