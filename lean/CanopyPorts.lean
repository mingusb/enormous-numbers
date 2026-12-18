import CanopyNetwork

/-! A fixed address for every finite network. Two numbers are
packed in disjoint intervals between consecutive squares. -/

namespace Canopy
open Classical
noncomputable section

def pack (i j : Nat) := (i+j)*(i+j)+i

def port : Net → Nat
  | .equal d i j => pack 0 (pack d (pack i j))
  | .apply d f i j => pack 1 (pack d (pack f (pack i j)))
  | .after i j => pack 2 (pack i j)
  | .sum i j k => pack 3 (pack i (pack j k))
  | .product i j k => pack 4 (pack i (pack j k))
  | .probe i j => pack 5 (pack i j)
  | .deny p q => pack 6 (pack (port p) (port q))
  | .hide d i p => pack 7 (pack d (pack i (port p)))
  | .access d i j k p => pack 8 (pack d (pack i (pack j (pack k (port p)))))

def plug (e : Nat) : Net :=
  if h : ∃ q, port q = e then choose h else .after 1 2

end
end Canopy
