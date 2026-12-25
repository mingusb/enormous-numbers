structure Match {d} (v w : Board d) (f : Vertex → Vertex) : Prop where
  maps : ∀ x, allowed v x → allowed w (f x)
  inj : ∀ x y, allowed v x → allowed v y → f x = f y → x = y
  edges : ∀ x y, allowed v x → allowed v y → (link x y ↔ link (f x) (f y))
def embeds {d} (v w : Board d) := ∃ f, Match v w f
def size (n) := record (@embeds (n+2)) (fun i => Box (2*(n+2)+i))
def fiftyNinthEntry := Incidence.size fiftyEighthEntry
