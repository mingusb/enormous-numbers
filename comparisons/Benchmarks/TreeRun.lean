import TreePacking
namespace TreeTape.Equivalence
open TreeExistence TreeTape.Ops Classical
open SetCoding (N)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

open BoardTransfer.Frame

theorem successToTree (n : ℕ) (_pos : 0<n) (h : n ≤ treeValue) :
    Successful n := by
  obtain ⟨d,w⟩ := (corresponds treeValue).mp actual.1
  let r : Records n := fun i hi => pack (w i (lt_of_lt_of_le hi h)).1
  refine ⟨write r,entered r,?_⟩
  intro i j l hj hm
  have hi := l.trans hj
  have e := (mapIff (rep r hi) (rep r hj)).mp hm
  exact (w i (lt_of_lt_of_le hi h)).2 j (lt_of_lt_of_le hj h) l
    (Data.convert (w i (lt_of_lt_of_le hi h)).1 (w j (lt_of_lt_of_le hj h)).1 e)

theorem beaverTree : BBB 1000 > treeValue := by
  obtain ⟨_,b⟩ := successBound
  exact beats successToTree b

theorem beaverTrue : decide (BBB 1000 > treeValue) = true := decide_eq_true beaverTree
theorem treeFalse : decide (treeValue > BBB 1000) = false :=
  decide_eq_false (not_lt_of_gt beaverTree)

#print axioms successToTree
#print axioms beaverTree
#print axioms beaverTrue
#print axioms treeFalse
end
end TreeTape.Equivalence
