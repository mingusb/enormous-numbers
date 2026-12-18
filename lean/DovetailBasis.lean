import DovetailBase

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

open Fusion.Dot

theorem hasBlank : Knows.{9} (blank) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=0) rfl))

theorem hasSpace : Knows.{9} (space) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=1) rfl))

theorem hasPair : Knows.{9} (pair) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=2) rfl))

theorem hasUnpair : Knows.{9} (byPair) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=3) rfl))

theorem hasUnspace : Knows.{9} (bySpace) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=4) rfl))

theorem hasUnval : Knows.{9} (byValue) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=5) rfl))

theorem hasReadT : Knows.{9} (typeOr) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=6) rfl))

theorem hasApplyTm : Knows.{9} (evalAt) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=7) rfl))

theorem hasSection : Knows.{9} (sectionAt) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=8) rfl))

theorem hasRealize : Knows.{9} (realize) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=9) rfl))

theorem hasAssemble : Knows.{9} (assemble) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=10) rfl))

theorem hasPick : Knows.{9} (chooseAt) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=11) rfl))

theorem hasAll : Knows.{9} (allAt) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=12) rfl))

theorem hasRel : Knows.{9} (restrict) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=13) rfl))

theorem hasCheck : Knows.{9} (constrain) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=14) rfl))

theorem hasProject : Knows.{9} (project) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=15) rfl))

theorem hasReadN : Knows.{9} (countCase) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=16) rfl))

theorem hasNumber : Knows.{9} (putCount) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=17) rfl))

theorem hasTest : Knows.{9} (putMark) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=18) rfl))

theorem hasArrow : Knows.{9} (arrow) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=19) rfl))

theorem hasFamily : Knows.{9} (family) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=20) rfl))

theorem hasProd : Knows.{9} (product) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=0) rfl))

theorem hasEither : Knows.{9} (either) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=1) rfl))

theorem hasJoin : Knows.{9} (join) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=2) rfl))

theorem hasFirst : Knows.{9} (first) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=3) rfl))

theorem hasSecond : Knows.{9} (second) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=4) rfl))

theorem hasInl : Knows.{9} (inl) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=5) rfl))

theorem hasInr : Knows.{9} (inr) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=6) rfl))

theorem hasList : Knows.{9} (@List.{8}) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=7) rfl))

theorem hasEmpty : Knows.{9} (empty) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=8) rfl))

theorem hasPrepend : Knows.{9} (prepend) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=9) rfl))

theorem hasLen : Knows.{9} (len) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=10) rfl))

theorem hasCat : Knows.{9} (cat) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=11) rfl))

theorem hasMem : Knows.{9} (mem) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=12) rfl))

theorem hasGet : Knows.{9} (get) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=13) rfl))

theorem hasKeep : Knows.{9} (keep) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=14) rfl))

theorem hasMap : Knows.{9} (map) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=15) rfl))

theorem hasFlat : Knows.{9} (flat) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=16) rfl))

theorem hasTree : Knows.{9} (Tree) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=17) rfl))

theorem hasLeaf : Knows.{9} (leaf) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=18) rfl))

theorem hasUnaryNode : Knows.{9} (unaryNode) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=19) rfl))

theorem hasFork : Knows.{9} (fork) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=20) rfl))

theorem hasFan : Knows.{9} (fan) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=21) rfl))

end
end Dovetail.Code
