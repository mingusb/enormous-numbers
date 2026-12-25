def lowBit := test z zero (test (dec z) (inc zero) (call zero zero (dec (dec z))))
def minus := test (dec y) zero (test z (dec y) (call zero (dec y) (dec z)))
def proc := test x (test y lowBit minus) routine
def checkBid := call zero (inc (call x zero x)) y
def referee := test x (inc zero)
  (test (call zero zero x)
    (test z (test checkBid zero (inc zero)) (mul (inc (inc zero)) z))
    (dec x))
def contest (p e : Expr) : Box := ⟨p,e,proc,referee⟩
def due (m : Nat) := repeatOp PlotScale.unit (2*m) (2*m)
