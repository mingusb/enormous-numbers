inductive Embeds {A : Type} (R : A → A → Prop) : List A → List A → Prop
  | nil : Embeds R [] []
  | drop {a u v} : Embeds R u v → Embeds R u (a::v)
  | keep {a b u v} : R a b → Embeds R u v → Embeds R (a::u) (b::v)
