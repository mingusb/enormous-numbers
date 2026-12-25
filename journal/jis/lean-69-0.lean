abbrev Seq := Nat → Int
def sum (f : Seq) : Seq
  | 0 => 0
  | i+1 => sum f i + f i
def raw (f : Seq) (i r : Nat) := sum (fun j => f (i+j)) r
def energy (f : Seq) (p r : Nat) := sum (fun i => raw f i r ^ 2) p
def meter (m p : Nat) (f : Seq) : Seq :=
  fun j => 4^(m+1-j) * energy f p (2^j)
def loss (E : Seq) (j) := E j - E (j+1)
