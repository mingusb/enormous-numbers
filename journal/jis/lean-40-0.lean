abbrev Row := Tape → Int
abbrev Table := Tape → Row
inductive Span : List Row → Row → Prop
  | nil : Span [] (fun _ => 0)
  | add {l u} (v : Row) (a : Int) : Span l u →
      Span (v::l) (fun y => a * v y + u y)
def signal (f : Tape → Bool) (x y : Tape) : Int :=
  if f (Wire.masked x y) then -1 else 1
def gain (m : Nat) (d : Int) (h a : Row) :=
  2 * d * dot m h a - dot m a a
