def routine := test y
  (test z x (call (call x (dec x) x) zero (dec z)))
  (test (dec y) (mul x z)
    (test z (inc zero) (call x (dec y) (call x y (dec z)))))
def main := call x zero (call x (dec x) x)
