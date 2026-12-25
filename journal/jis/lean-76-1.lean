def sign (i : Nat) : Int := if i%2=0 then 1 else -1
def row : Nat → Book
  | 0,_,_ => 1
  | d+1,i,j =>
    if j < 2^d then row d (i/2) j
    else sign i * row d (i/2) (j-2^d)
def pack (m) := peak (fun k => ∃ a, admits m k a)
def room (n) := pack (2^Echo.result n)
def seventySixthEntry := ChorusCode.room seventyFifthEntry
