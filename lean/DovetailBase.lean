import DovetailAssembly

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem hasZero : Knows.{0} ((0:Nat)) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=0) rfl))

theorem hasOne : Knows.{0} ((1:Nat)) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=1) rfl))

theorem hasTwo : Knows.{0} ((2:Nat)) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=2) rfl))

theorem hasInc : Knows.{0} (Nat.succ) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=3) rfl))

theorem hasAdd : Knows.{0} (Nat.add) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=4) rfl))

theorem hasSub : Knows.{0} (Nat.sub) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=5) rfl))

theorem hasMul : Knows.{0} (Nat.mul) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=6) rfl))

theorem hasDiv : Knows.{0} (Nat.div) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=7) rfl))

theorem hasMod : Knows.{0} (Nat.mod) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=8) rfl))

theorem hasPow : Knows.{0} (Nat.pow) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=9) rfl))

theorem hasMax : Knows.{0} (max : Nat → Nat → Nat) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=10) rfl))

theorem hasMin : Knows.{0} (min : Nat → Nat → Nat) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=11) rfl))

theorem hasLe : Knows.{0} (Nat.le) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=12) rfl))

theorem hasLt : Knows.{0} (Nat.lt) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=13) rfl))

theorem hasRange : Knows.{0} (List.range) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=14) rfl))

theorem hasSum : Knows.{0} (fun l : List Nat => l.sum) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=15) rfl))

theorem hasNot : Knows.{0} (Not) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=16) rfl))

theorem hasAnd : Knows.{0} (And) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=17) rfl))

theorem hasOr : Knows.{0} (Or) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=18) rfl))

theorem hasYes : Knows.{0} (True) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=19) rfl))

theorem hasNo : Knows.{0} (False) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=20) rfl))

theorem hasTt : Knows.{0} (true) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=21) rfl))

theorem hasFf : Knows.{0} (false) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=22) rfl))

end
end Dovetail.Code
