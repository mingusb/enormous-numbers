def pack : List Bool → Nat
  | [] => 0
  | b :: tail => 2 * pack tail + b.toNat
def output (r : Nat) := pack (trace r)

def finish (width : Nat) := max width (latest (roster width))
def record (width : Nat) := output (finish width)

noncomputable def hundredSixthEntry : Nat := Dovetail.record Dovetail.Code.width
