import DovetailBasis

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem hasNilD : Knows.{9} ([] : List Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=0) rfl))

theorem hasConsD : Knows.{9} (@List.cons Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=1) rfl))

theorem hasHeadD : Knows.{9} (@List.headD Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=4) rfl))

theorem hasTailD : Knows.{9} (@List.tail Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=5) rfl))

theorem hasEqD : Knows.{9} (@Eq Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=7) rfl))

theorem hasCondD : Knows.{9} (@branch Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=9) rfl))

theorem hasLoopD : Knows.{9} (@loop Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=10) rfl))

theorem hasNilF : Knows.{9} ([] : List ((List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=0) rfl))

theorem hasConsF : Knows.{9} (@List.cons ((List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=1) rfl))

theorem hasAppendF : Knows.{9} (@List.append ((List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=2) rfl))

theorem hasLoopF : Knows.{9} (@loop ((List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=10) rfl))

theorem hasNilG : Knows.{9} ([] : List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (List.mem_of_getElem? (i:=0) rfl))

theorem hasConsG : Knows.{9} (@List.cons (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (List.mem_of_getElem? (i:=1) rfl))

theorem hasLengthG : Knows.{9} (@List.length (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (List.mem_of_getElem? (i:=3) rfl))

theorem hasConcatG : Knows.{9} (@List.flatten (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (List.mem_of_getElem? (i:=6) rfl))

theorem hasLoopN : Knows.{0} (@loop Nat) 1 :=
  atom.{0} (singleOp.{0} (fits Nat) (List.mem_of_getElem? (i:=10) rfl))

theorem hasLoopS : Knows.{9} (@loop (List Message)) 1 :=
  atom.{9} (singleOp.{9} (fits (List Message)) (List.mem_of_getElem? (i:=10) rfl))

theorem hasChooseR : Knows.{0} (@select (Nat → Nat)) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → Nat)) (List.mem_of_getElem? (i:=8) rfl))

theorem hasEarlierR : Knows.{0} (@earlier (Nat → Nat)) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → Nat)) (List.mem_of_getElem? (i:=11) rfl))

theorem hasLoopR : Knows.{0} (@loop (Nat → Nat)) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → Nat)) (List.mem_of_getElem? (i:=10) rfl))

theorem hasLoopPool : Knows.{9} (@loop (List ((List Message) → Message))) 1 :=
  atom.{9} (singleOp.{9} (fits (List ((List Message) → Message))) (List.mem_of_getElem? (i:=10) rfl))

theorem hasLoopTable : Knows.{0} (@loop (Nat → Nat → Nat)) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → Nat → Nat)) (List.mem_of_getElem? (i:=10) rfl))

theorem hasLoopOp : Knows.{0} (@loop ((Nat → Nat) → Nat → Nat)) 1 :=
  atom.{0} (singleOp.{0} (fits ((Nat → Nat) → Nat → Nat)) (List.mem_of_getElem? (i:=10) rfl))

theorem hasMapGF : Knows.{9} (@List.map (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message) ((List Message) → Message)) 1 :=
  atom.{9} (doubleOp.{9,9} (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=2) rfl))

theorem hasMapFN : Knows.{9} (@List.map ((List Message) → Message) Nat) 1 :=
  atom.{9} (doubleOp.{9,0} (fits ((List Message) → Message)) (fits Nat) (List.mem_of_getElem? (i:=2) rfl))

theorem hasMapNN : Knows.{0} (@List.map Nat Nat) 1 :=
  atom.{0} (doubleOp.{0,0} (fits Nat) (fits Nat) (List.mem_of_getElem? (i:=2) rfl))

theorem hasMapDG : Knows.{9} (@List.map Message (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) 1 :=
  atom.{9} (doubleOp.{9,9} (fits Message) (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (List.mem_of_getElem? (i:=2) rfl))

theorem hasEachF : Knows.{9} (@List.flatMap ((List Message) → Message) ((List Message) → Message)) 1 :=
  atom.{9} (doubleOp.{9,9} (fits ((List Message) → Message)) (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=3) rfl))

end
end Dovetail.Code
