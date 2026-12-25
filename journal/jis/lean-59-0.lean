abbrev Board (d : Nat) := Vec (2^d)
inductive Vertex
  | port (i : Nat)
  | copy (mask number : Nat)
def allowed {d} (v : Board d) : Vertex → Prop
  | port i => i < d
  | copy a k => ∃ e : a < 2^d, k < v ⟨a,e⟩
def link : Vertex → Vertex → Prop
  | port i,copy a _ | copy a _,port i => a.testBit i = true
  | _,_ => False
