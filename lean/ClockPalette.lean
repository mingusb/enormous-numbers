import ClockNetwork
import TaggedData

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

/-! The palette is closed across a rectangle of universe levels.
A sort gate, a function gate and an application gate are available
for every ordered choice of a domain and a fibre. -/

set_option linter.checkUnivs false

def trio.{i,j} : List Gate.{max 16 (i+1) (j+1) ((imax i j)+1)} :=
  [prodGate.{16,i,j},fnGate.{16,i,j},feedGate.{16,i,j}]

def row.{i} : List (List Gate.{max 16 (i+1)}) :=
  [trio.{i,0},
   trio.{i,1},
   trio.{i,2},
   trio.{i,3},
   trio.{i,4},
   trio.{i,5},
   trio.{i,6},
   trio.{i,7},
   trio.{i,8},
   trio.{i,9},
   trio.{i,10},
   trio.{i,11},
   trio.{i,12},
   trio.{i,13},
   trio.{i,14},
   trio.{i,15}]

def grid : List (List (List Gate.{16})) :=
  [row.{0},row.{1},row.{2},row.{3},row.{4},row.{5},row.{6},row.{7},row.{8},row.{9},row.{10},row.{11},row.{12},row.{13},row.{14},row.{15}]

def basics : List Signal.{16} :=
  [constant.{16,_} (Sort 0),
   constant.{16,_} (Sort 1),
   constant.{16,_} (Sort 2),
   constant.{16,_} (Sort 3),
   constant.{16,_} (Sort 4),
   constant.{16,_} (Sort 5),
   constant.{16,_} (Sort 6),
   constant.{16,_} (Sort 7),
   constant.{16,_} (Sort 8),
   constant.{16,_} (Sort 9),
   constant.{16,_} (Sort 10),
   constant.{16,_} (Sort 11),
   constant.{16,_} (Sort 12),
   constant.{16,_} (Sort 13),
   constant.{16,_} (Sort 14),
   constant.{16,_} (Nat),
   constant.{16,_} (Bool),
   constant.{16,_} (Int),
   constant.{16,_} (Unit),
   constant.{16,_} (Empty),
   constant.{16,_} (True),
   constant.{16,_} (False),
   constant.{16,_} (true),
   constant.{16,_} (false),
   constant.{16,_} (()),
   constant.{16,_} (0),
   constant.{16,_} (1),
   constant.{16,_} (2),
   constant.{16,_} (Nat.succ),
   constant.{16,_} (Nat.pred),
   constant.{16,_} (Nat.add),
   constant.{16,_} (Nat.mul),
   constant.{16,_} (Nat.sub),
   constant.{16,_} (Nat.div),
   constant.{16,_} (Nat.mod),
   constant.{16,_} (Nat.pow),
   constant.{16,_} (Nat.le),
   constant.{16,_} (Nat.lt),
   constant.{16,_} ((max : Nat → Nat → Nat)),
   constant.{16,_} ((min : Nat → Nat → Nat)),
   constant.{16,_} (List.range),
   constant.{16,_} ((fun l : List Nat => l.sum)),
   constant.{16,_} (And),
   constant.{16,_} (Or),
   constant.{16,_} (Not),
   constant.{16,_} (Iff),
   constant.{16,_} (Decidable),
   constant.{16,_} (Classical.propDecidable),
   constant.{16,_} (@Decidable.decide),
   constant.{16,_} (Fusion.Dot),
   constant.{16,_} (Fusion.Dot.blank),
   constant.{16,_} (Fusion.Dot.space),
   constant.{16,_} (@Fusion.Dot.point),
   constant.{16,_} (Fusion.Dot.pair),
   constant.{16,_} (@Fusion.Shape),
   constant.{16,_} (@Fusion.Shape.atom),
   constant.{16,_} (@Fusion.Shape.pendant),
   constant.{16,_} (@Fusion.Shape.bridge),
   constant.{16,_} (@Fusion.Shape.spray)]

end
end ReturnLaw.Clock
