import DovetailDecision

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem hasNilB : Knows.{0} (([] : List Bool)) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=0) rfl))

theorem hasConsB : Knows.{0} (@List.cons Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=1) rfl))

theorem hasLengthB : Knows.{0} (@List.length Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=3) rfl))

theorem hasHeadB : Knows.{0} (@List.headD Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=4) rfl))

theorem hasTailB : Knows.{0} (@List.tail Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=5) rfl))

theorem hasEqB : Knows.{0} (@Eq Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=7) rfl))

theorem hasBranchP : Knows.{0} (@branch Prop) 1 :=
  atom.{0} (singleOp.{0} (fits Prop) (List.mem_of_getElem? (i:=9) rfl))

theorem hasLoopQ : Knows.{0} (@loop Dovetail.Query) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → (List Bool) → (List Bool) → Prop)) (List.mem_of_getElem? (i:=10) rfl))

theorem hasSelectN : Knows.{0} (@select Nat) 1 :=
  atom.{0} (singleOp.{0} (fits Nat) (List.mem_of_getElem? (i:=8) rfl))

theorem forallEq {A : Type} (p : A → Prop) : p = (fun _ => True) ↔ ∀ x, p x := by
  constructor
  · rintro rfl x
    exact True.intro
  · intro h
    funext x
    exact propext ⟨fun _ => True.intro,fun _ => h x⟩

theorem hasEqPredN : Knows.{0} (@Eq (Nat → Prop)) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → Prop)) (List.mem_of_getElem? (i:=7) rfl))

theorem hasAllN : Knows.{0} (fun p : Nat → Prop => ∀ x, p x) 7 := by
  let s1 := extend home (Nat → Prop)
  have u0 := hasEqPredN.any s1
  have u1 := variableHere home (Nat → Prop)
  have u2 := app00 u0 u1
  let s2 := extend s1 Nat
  have u3 := hasYes.any s2
  have u4 := lam00 u3
  have u5 := app00 u2 u4
  have u6 := lam00 u5
  refine Has.same.{0,_} u6 ?_
  intro _
  funext p
  exact propext (forallEq p)

theorem hasEqPredNext : Knows.{0} (@Eq ((Nat → Bool → Nat) → Prop)) 1 :=
  atom.{0} (singleOp.{0} (fits ((Nat → Bool → Nat) → Prop)) (List.mem_of_getElem? (i:=7) rfl))

theorem hasAllNext : Knows.{0} (fun p : (Nat → Bool → Nat) → Prop => ∀ x, p x) 7 := by
  let s1 := extend home ((Nat → Bool → Nat) → Prop)
  have u0 := hasEqPredNext.any s1
  have u1 := variableHere home ((Nat → Bool → Nat) → Prop)
  have u2 := app00 u0 u1
  let s2 := extend s1 (Nat → Bool → Nat)
  have u3 := hasYes.any s2
  have u4 := lam00 u3
  have u5 := app00 u2 u4
  have u6 := lam00 u5
  refine Has.same.{0,_} u6 ?_
  intro _
  funext p
  exact propext (forallEq p)

theorem hasEqPredMask : Knows.{0} (@Eq ((Nat → Bool → Bool) → Prop)) 1 :=
  atom.{0} (singleOp.{0} (fits ((Nat → Bool → Bool) → Prop)) (List.mem_of_getElem? (i:=7) rfl))

theorem hasAllMask : Knows.{0} (fun p : (Nat → Bool → Bool) → Prop => ∀ x, p x) 7 := by
  let s1 := extend home ((Nat → Bool → Bool) → Prop)
  have u0 := hasEqPredMask.any s1
  have u1 := variableHere home ((Nat → Bool → Bool) → Prop)
  have u2 := app00 u0 u1
  let s2 := extend s1 (Nat → Bool → Bool)
  have u3 := hasYes.any s2
  have u4 := lam00 u3
  have u5 := app00 u2 u4
  have u6 := lam00 u5
  refine Has.same.{0,_} u6 ?_
  intro _
  funext p
  exact propext (forallEq p)

theorem hasEqPredWord : Knows.{0} (@Eq ((List Bool) → Prop)) 1 :=
  atom.{0} (singleOp.{0} (fits ((List Bool) → Prop)) (List.mem_of_getElem? (i:=7) rfl))

theorem hasAllWord : Knows.{0} (fun p : (List Bool) → Prop => ∀ x, p x) 7 := by
  let s1 := extend home ((List Bool) → Prop)
  have u0 := hasEqPredWord.any s1
  have u1 := variableHere home ((List Bool) → Prop)
  have u2 := app00 u0 u1
  let s2 := extend s1 (List Bool)
  have u3 := hasYes.any s2
  have u4 := lam00 u3
  have u5 := app00 u2 u4
  have u6 := lam00 u5
  refine Has.same.{0,_} u6 ?_
  intro _
  funext p
  exact propext (forallEq p)

end
end Dovetail.Code
