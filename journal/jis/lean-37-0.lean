abbrev Cyc (a : Nat) := Fin (2^a)
def space : Shape → Type
  | [] => Unit
  | a::s => Cyc a × space s
def plus {a : Nat} (x y : Cyc a) : Cyc a :=
  ⟨(x.val+y.val) % 2^a,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
def add : (s : Shape) → space s → space s → space s
  | [],_,_ => ()
  | _::s,(x,u),(y,v) => (plus x y,add s u v)
