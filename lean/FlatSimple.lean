import FlatRead

namespace FlatTables
open Classical Census Harmonics
noncomputable section

def hasTag (t : Tag) := single fun _ _ x => x.1 = t
def identity := double fun x y => x = y
def raised := single fun _ _ x => x = ([2],embed True)
def zero := single fun _ _ x => x = ([1],embed 0)
def nextTo := double fun x y => ∃ i : Nat, x = ([1],embed i) ∧ y = ([1],embed (i+1))
def lit := single fun _ z x => ∃ i, x = ([1],embed i) ∧ z i = true
def owner := double fun x y => ∃ i : Point.{0}, x = ([4],embedOne i) ∧ y = ([3],embedOne i.1)
def ownerUp := double fun x y => ∃ i : Point.{1}, x = ([6],embedTwo i) ∧ y = ([5],embedTwo i.1)

theorem readTag (a) : pull (hasTag (tag a)) = valid a := by
  apply one
  · simp [valid]
  intro M z x r
  rw [tagOne]
  simp [valid]

theorem readEq : pull identity = equation := two fun _ _ _ => same

theorem readTruth : pull raised = sign := by
  apply one
  · simp [sign]
  intro M z x r
  change letter x = letter (M:=M) ⟨.truth,ULift.up True⟩ ↔ _
  simp [same,sign]

theorem readZero : pull zero = origin := by
  apply one
  · simp [origin]
  intro M z x r
  change letter x = letter (M:=M) ⟨.number,ULift.up 0⟩ ↔ _
  simp [same,origin]

theorem readBit : pull lit = bitAt := by
  apply one
  · simp [bitAt]
  intro M z x r
  change (∃ i, letter x = letter (M:=M) ⟨.number,ULift.up i⟩ ∧ z i = true) ↔ _
  simp [same,bitAt]

theorem readNext : pull nextTo = successor := by
  apply two
  intro M x y
  change (∃ i : Nat, letter x = letter (M:=M) ⟨.number,ULift.up i⟩ ∧
    letter y = letter (M:=M) ⟨.number,ULift.up (i+1)⟩) ↔ _
  simp [same]

theorem readOwner : pull owner = baseOf := by
  apply two
  intro M x y
  change (∃ i : Point.{0}, letter x = letter (M:=M) ⟨.element,ULift.up i⟩ ∧
    letter y = letter (M:=M) ⟨.family,ULift.up i.1⟩) ↔ _
  simp [same]

theorem readUp : pull ownerUp = fiberOf := by
  apply two
  intro M x y
  change (∃ i : Point.{1}, letter x = letter (M:=M) ⟨.member,i⟩ ∧
    letter y = letter (M:=M) ⟨.classOf,i.1⟩) ↔ _
  simp [same]

end
end FlatTables
