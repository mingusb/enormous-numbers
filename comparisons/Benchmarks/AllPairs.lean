import SetCoding
import TreeMaximum
import TreeRun

/- Every row uses the two natural numbers directly. No ordering is assumed
from the order of their labels. An expression counts as proved only if its
theorem has been checked. Both TreeExistence.maximum and SetCoding.runCoding are proved. -/
namespace PairwiseNumbers
open BlogExample BoardTransfer.Frame Sixteen
open Completion.Protection.Direct.Compact.Certification (rayoBits)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000

abbrev R := rayoBits
abbrev TREE3 := TreeExistence.treeValue

theorem treeComparison : BBB 1000 > TREE3 :=
  TreeTape.Equivalence.beaverTree

theorem rayoComparison : R > TREE3 :=
  BenchmarkOrder.aboveTree TreeExistence.actual

def gtNat (x y : Nat) := decide (x > y)

private theorem asBit (x y : Nat) (h : x > y) : gtNat x y = true :=
  decide_eq_true h

def check_bbb_tree : Bool := gtNat (BBB 1000) TREE3
theorem bbb_tree : BBB 1000 > TREE3 := treeComparison
theorem bit_bbb_tree : check_bbb_tree = true := TreeTape.Equivalence.beaverTrue
#check bbb_tree
#print axioms bit_bbb_tree

def check_r_bbb : Bool := gtNat (R) (BBB 1000)
theorem r_bbb : R > BBB 1000 :=
  SetCoding.rayoBBB
theorem bit_r_bbb : check_r_bbb = true :=
  asBit (R) (BBB 1000) (r_bbb)
#check r_bbb
#print axioms bit_r_bbb

def check_r_tree : Bool := gtNat (R) (TREE3)
theorem r_tree : R > TREE3 :=
  BenchmarkOrder.aboveTree (TreeExistence.actual)
theorem bit_r_tree : check_r_tree = true :=
  asBit (R) (TREE3) (r_tree)
#check r_tree
#print axioms bit_r_tree

def check_a1_bbb : Bool := gtNat (A 1) (BBB 1000)
theorem a1_bbb : A 1 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 1 (by decide) (by decide))
theorem bit_a1_bbb : check_a1_bbb = true :=
  asBit (A 1) (BBB 1000) (a1_bbb)
#check a1_bbb
#print axioms bit_a1_bbb

def check_a1_tree : Bool := gtNat (A 1) (TREE3)
theorem a1_tree : A 1 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 1 (by decide) (by decide))
theorem bit_a1_tree : check_a1_tree = true :=
  asBit (A 1) (TREE3) (a1_tree)
#check a1_tree
#print axioms bit_a1_tree

def check_a1_r : Bool := gtNat (A 1) (R)
theorem a1_r : A 1 > R :=
  RayoBound.allSixteen 1 (by decide) (by decide)
theorem bit_a1_r : check_a1_r = true :=
  asBit (A 1) (R) (a1_r)
#check a1_r
#print axioms bit_a1_r

def check_a2_bbb : Bool := gtNat (A 2) (BBB 1000)
theorem a2_bbb : A 2 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 2 (by decide) (by decide))
theorem bit_a2_bbb : check_a2_bbb = true :=
  asBit (A 2) (BBB 1000) (a2_bbb)
#check a2_bbb
#print axioms bit_a2_bbb

def check_a2_tree : Bool := gtNat (A 2) (TREE3)
theorem a2_tree : A 2 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 2 (by decide) (by decide))
theorem bit_a2_tree : check_a2_tree = true :=
  asBit (A 2) (TREE3) (a2_tree)
#check a2_tree
#print axioms bit_a2_tree

def check_a2_r : Bool := gtNat (A 2) (R)
theorem a2_r : A 2 > R :=
  RayoBound.allSixteen 2 (by decide) (by decide)
theorem bit_a2_r : check_a2_r = true :=
  asBit (A 2) (R) (a2_r)
#check a2_r
#print axioms bit_a2_r

def check_a2_a1 : Bool := gtNat (A 2) (A 1)
theorem a2_a1 : A 2 > A 1 :=
  Sixteen.strict (i:=1) (j:=2) (by decide) (by decide) (by decide)
theorem bit_a2_a1 : check_a2_a1 = true :=
  asBit (A 2) (A 1) (a2_a1)
#check a2_a1
#print axioms bit_a2_a1

def check_a3_bbb : Bool := gtNat (A 3) (BBB 1000)
theorem a3_bbb : A 3 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 3 (by decide) (by decide))
theorem bit_a3_bbb : check_a3_bbb = true :=
  asBit (A 3) (BBB 1000) (a3_bbb)
#check a3_bbb
#print axioms bit_a3_bbb

def check_a3_tree : Bool := gtNat (A 3) (TREE3)
theorem a3_tree : A 3 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 3 (by decide) (by decide))
theorem bit_a3_tree : check_a3_tree = true :=
  asBit (A 3) (TREE3) (a3_tree)
#check a3_tree
#print axioms bit_a3_tree

def check_a3_r : Bool := gtNat (A 3) (R)
theorem a3_r : A 3 > R :=
  RayoBound.allSixteen 3 (by decide) (by decide)
theorem bit_a3_r : check_a3_r = true :=
  asBit (A 3) (R) (a3_r)
#check a3_r
#print axioms bit_a3_r

def check_a3_a1 : Bool := gtNat (A 3) (A 1)
theorem a3_a1 : A 3 > A 1 :=
  Sixteen.strict (i:=1) (j:=3) (by decide) (by decide) (by decide)
theorem bit_a3_a1 : check_a3_a1 = true :=
  asBit (A 3) (A 1) (a3_a1)
#check a3_a1
#print axioms bit_a3_a1

def check_a3_a2 : Bool := gtNat (A 3) (A 2)
theorem a3_a2 : A 3 > A 2 :=
  Sixteen.strict (i:=2) (j:=3) (by decide) (by decide) (by decide)
theorem bit_a3_a2 : check_a3_a2 = true :=
  asBit (A 3) (A 2) (a3_a2)
#check a3_a2
#print axioms bit_a3_a2

def check_a4_bbb : Bool := gtNat (A 4) (BBB 1000)
theorem a4_bbb : A 4 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 4 (by decide) (by decide))
theorem bit_a4_bbb : check_a4_bbb = true :=
  asBit (A 4) (BBB 1000) (a4_bbb)
#check a4_bbb
#print axioms bit_a4_bbb

def check_a4_tree : Bool := gtNat (A 4) (TREE3)
theorem a4_tree : A 4 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 4 (by decide) (by decide))
theorem bit_a4_tree : check_a4_tree = true :=
  asBit (A 4) (TREE3) (a4_tree)
#check a4_tree
#print axioms bit_a4_tree

def check_a4_r : Bool := gtNat (A 4) (R)
theorem a4_r : A 4 > R :=
  RayoBound.allSixteen 4 (by decide) (by decide)
theorem bit_a4_r : check_a4_r = true :=
  asBit (A 4) (R) (a4_r)
#check a4_r
#print axioms bit_a4_r

def check_a4_a1 : Bool := gtNat (A 4) (A 1)
theorem a4_a1 : A 4 > A 1 :=
  Sixteen.strict (i:=1) (j:=4) (by decide) (by decide) (by decide)
theorem bit_a4_a1 : check_a4_a1 = true :=
  asBit (A 4) (A 1) (a4_a1)
#check a4_a1
#print axioms bit_a4_a1

def check_a4_a2 : Bool := gtNat (A 4) (A 2)
theorem a4_a2 : A 4 > A 2 :=
  Sixteen.strict (i:=2) (j:=4) (by decide) (by decide) (by decide)
theorem bit_a4_a2 : check_a4_a2 = true :=
  asBit (A 4) (A 2) (a4_a2)
#check a4_a2
#print axioms bit_a4_a2

def check_a4_a3 : Bool := gtNat (A 4) (A 3)
theorem a4_a3 : A 4 > A 3 :=
  Sixteen.strict (i:=3) (j:=4) (by decide) (by decide) (by decide)
theorem bit_a4_a3 : check_a4_a3 = true :=
  asBit (A 4) (A 3) (a4_a3)
#check a4_a3
#print axioms bit_a4_a3

def check_a5_bbb : Bool := gtNat (A 5) (BBB 1000)
theorem a5_bbb : A 5 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 5 (by decide) (by decide))
theorem bit_a5_bbb : check_a5_bbb = true :=
  asBit (A 5) (BBB 1000) (a5_bbb)
#check a5_bbb
#print axioms bit_a5_bbb

def check_a5_tree : Bool := gtNat (A 5) (TREE3)
theorem a5_tree : A 5 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 5 (by decide) (by decide))
theorem bit_a5_tree : check_a5_tree = true :=
  asBit (A 5) (TREE3) (a5_tree)
#check a5_tree
#print axioms bit_a5_tree

def check_a5_r : Bool := gtNat (A 5) (R)
theorem a5_r : A 5 > R :=
  RayoBound.allSixteen 5 (by decide) (by decide)
theorem bit_a5_r : check_a5_r = true :=
  asBit (A 5) (R) (a5_r)
#check a5_r
#print axioms bit_a5_r

def check_a5_a1 : Bool := gtNat (A 5) (A 1)
theorem a5_a1 : A 5 > A 1 :=
  Sixteen.strict (i:=1) (j:=5) (by decide) (by decide) (by decide)
theorem bit_a5_a1 : check_a5_a1 = true :=
  asBit (A 5) (A 1) (a5_a1)
#check a5_a1
#print axioms bit_a5_a1

def check_a5_a2 : Bool := gtNat (A 5) (A 2)
theorem a5_a2 : A 5 > A 2 :=
  Sixteen.strict (i:=2) (j:=5) (by decide) (by decide) (by decide)
theorem bit_a5_a2 : check_a5_a2 = true :=
  asBit (A 5) (A 2) (a5_a2)
#check a5_a2
#print axioms bit_a5_a2

def check_a5_a3 : Bool := gtNat (A 5) (A 3)
theorem a5_a3 : A 5 > A 3 :=
  Sixteen.strict (i:=3) (j:=5) (by decide) (by decide) (by decide)
theorem bit_a5_a3 : check_a5_a3 = true :=
  asBit (A 5) (A 3) (a5_a3)
#check a5_a3
#print axioms bit_a5_a3

def check_a5_a4 : Bool := gtNat (A 5) (A 4)
theorem a5_a4 : A 5 > A 4 :=
  Sixteen.strict (i:=4) (j:=5) (by decide) (by decide) (by decide)
theorem bit_a5_a4 : check_a5_a4 = true :=
  asBit (A 5) (A 4) (a5_a4)
#check a5_a4
#print axioms bit_a5_a4

def check_a6_bbb : Bool := gtNat (A 6) (BBB 1000)
theorem a6_bbb : A 6 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 6 (by decide) (by decide))
theorem bit_a6_bbb : check_a6_bbb = true :=
  asBit (A 6) (BBB 1000) (a6_bbb)
#check a6_bbb
#print axioms bit_a6_bbb

def check_a6_tree : Bool := gtNat (A 6) (TREE3)
theorem a6_tree : A 6 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 6 (by decide) (by decide))
theorem bit_a6_tree : check_a6_tree = true :=
  asBit (A 6) (TREE3) (a6_tree)
#check a6_tree
#print axioms bit_a6_tree

def check_a6_r : Bool := gtNat (A 6) (R)
theorem a6_r : A 6 > R :=
  RayoBound.allSixteen 6 (by decide) (by decide)
theorem bit_a6_r : check_a6_r = true :=
  asBit (A 6) (R) (a6_r)
#check a6_r
#print axioms bit_a6_r

def check_a6_a1 : Bool := gtNat (A 6) (A 1)
theorem a6_a1 : A 6 > A 1 :=
  Sixteen.strict (i:=1) (j:=6) (by decide) (by decide) (by decide)
theorem bit_a6_a1 : check_a6_a1 = true :=
  asBit (A 6) (A 1) (a6_a1)
#check a6_a1
#print axioms bit_a6_a1

def check_a6_a2 : Bool := gtNat (A 6) (A 2)
theorem a6_a2 : A 6 > A 2 :=
  Sixteen.strict (i:=2) (j:=6) (by decide) (by decide) (by decide)
theorem bit_a6_a2 : check_a6_a2 = true :=
  asBit (A 6) (A 2) (a6_a2)
#check a6_a2
#print axioms bit_a6_a2

def check_a6_a3 : Bool := gtNat (A 6) (A 3)
theorem a6_a3 : A 6 > A 3 :=
  Sixteen.strict (i:=3) (j:=6) (by decide) (by decide) (by decide)
theorem bit_a6_a3 : check_a6_a3 = true :=
  asBit (A 6) (A 3) (a6_a3)
#check a6_a3
#print axioms bit_a6_a3

def check_a6_a4 : Bool := gtNat (A 6) (A 4)
theorem a6_a4 : A 6 > A 4 :=
  Sixteen.strict (i:=4) (j:=6) (by decide) (by decide) (by decide)
theorem bit_a6_a4 : check_a6_a4 = true :=
  asBit (A 6) (A 4) (a6_a4)
#check a6_a4
#print axioms bit_a6_a4

def check_a6_a5 : Bool := gtNat (A 6) (A 5)
theorem a6_a5 : A 6 > A 5 :=
  Sixteen.strict (i:=5) (j:=6) (by decide) (by decide) (by decide)
theorem bit_a6_a5 : check_a6_a5 = true :=
  asBit (A 6) (A 5) (a6_a5)
#check a6_a5
#print axioms bit_a6_a5

def check_a7_bbb : Bool := gtNat (A 7) (BBB 1000)
theorem a7_bbb : A 7 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 7 (by decide) (by decide))
theorem bit_a7_bbb : check_a7_bbb = true :=
  asBit (A 7) (BBB 1000) (a7_bbb)
#check a7_bbb
#print axioms bit_a7_bbb

def check_a7_tree : Bool := gtNat (A 7) (TREE3)
theorem a7_tree : A 7 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 7 (by decide) (by decide))
theorem bit_a7_tree : check_a7_tree = true :=
  asBit (A 7) (TREE3) (a7_tree)
#check a7_tree
#print axioms bit_a7_tree

def check_a7_r : Bool := gtNat (A 7) (R)
theorem a7_r : A 7 > R :=
  RayoBound.allSixteen 7 (by decide) (by decide)
theorem bit_a7_r : check_a7_r = true :=
  asBit (A 7) (R) (a7_r)
#check a7_r
#print axioms bit_a7_r

def check_a7_a1 : Bool := gtNat (A 7) (A 1)
theorem a7_a1 : A 7 > A 1 :=
  Sixteen.strict (i:=1) (j:=7) (by decide) (by decide) (by decide)
theorem bit_a7_a1 : check_a7_a1 = true :=
  asBit (A 7) (A 1) (a7_a1)
#check a7_a1
#print axioms bit_a7_a1

def check_a7_a2 : Bool := gtNat (A 7) (A 2)
theorem a7_a2 : A 7 > A 2 :=
  Sixteen.strict (i:=2) (j:=7) (by decide) (by decide) (by decide)
theorem bit_a7_a2 : check_a7_a2 = true :=
  asBit (A 7) (A 2) (a7_a2)
#check a7_a2
#print axioms bit_a7_a2

def check_a7_a3 : Bool := gtNat (A 7) (A 3)
theorem a7_a3 : A 7 > A 3 :=
  Sixteen.strict (i:=3) (j:=7) (by decide) (by decide) (by decide)
theorem bit_a7_a3 : check_a7_a3 = true :=
  asBit (A 7) (A 3) (a7_a3)
#check a7_a3
#print axioms bit_a7_a3

def check_a7_a4 : Bool := gtNat (A 7) (A 4)
theorem a7_a4 : A 7 > A 4 :=
  Sixteen.strict (i:=4) (j:=7) (by decide) (by decide) (by decide)
theorem bit_a7_a4 : check_a7_a4 = true :=
  asBit (A 7) (A 4) (a7_a4)
#check a7_a4
#print axioms bit_a7_a4

def check_a7_a5 : Bool := gtNat (A 7) (A 5)
theorem a7_a5 : A 7 > A 5 :=
  Sixteen.strict (i:=5) (j:=7) (by decide) (by decide) (by decide)
theorem bit_a7_a5 : check_a7_a5 = true :=
  asBit (A 7) (A 5) (a7_a5)
#check a7_a5
#print axioms bit_a7_a5

def check_a7_a6 : Bool := gtNat (A 7) (A 6)
theorem a7_a6 : A 7 > A 6 :=
  Sixteen.strict (i:=6) (j:=7) (by decide) (by decide) (by decide)
theorem bit_a7_a6 : check_a7_a6 = true :=
  asBit (A 7) (A 6) (a7_a6)
#check a7_a6
#print axioms bit_a7_a6

def check_a8_bbb : Bool := gtNat (A 8) (BBB 1000)
theorem a8_bbb : A 8 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 8 (by decide) (by decide))
theorem bit_a8_bbb : check_a8_bbb = true :=
  asBit (A 8) (BBB 1000) (a8_bbb)
#check a8_bbb
#print axioms bit_a8_bbb

def check_a8_tree : Bool := gtNat (A 8) (TREE3)
theorem a8_tree : A 8 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 8 (by decide) (by decide))
theorem bit_a8_tree : check_a8_tree = true :=
  asBit (A 8) (TREE3) (a8_tree)
#check a8_tree
#print axioms bit_a8_tree

def check_a8_r : Bool := gtNat (A 8) (R)
theorem a8_r : A 8 > R :=
  RayoBound.allSixteen 8 (by decide) (by decide)
theorem bit_a8_r : check_a8_r = true :=
  asBit (A 8) (R) (a8_r)
#check a8_r
#print axioms bit_a8_r

def check_a8_a1 : Bool := gtNat (A 8) (A 1)
theorem a8_a1 : A 8 > A 1 :=
  Sixteen.strict (i:=1) (j:=8) (by decide) (by decide) (by decide)
theorem bit_a8_a1 : check_a8_a1 = true :=
  asBit (A 8) (A 1) (a8_a1)
#check a8_a1
#print axioms bit_a8_a1

def check_a8_a2 : Bool := gtNat (A 8) (A 2)
theorem a8_a2 : A 8 > A 2 :=
  Sixteen.strict (i:=2) (j:=8) (by decide) (by decide) (by decide)
theorem bit_a8_a2 : check_a8_a2 = true :=
  asBit (A 8) (A 2) (a8_a2)
#check a8_a2
#print axioms bit_a8_a2

def check_a8_a3 : Bool := gtNat (A 8) (A 3)
theorem a8_a3 : A 8 > A 3 :=
  Sixteen.strict (i:=3) (j:=8) (by decide) (by decide) (by decide)
theorem bit_a8_a3 : check_a8_a3 = true :=
  asBit (A 8) (A 3) (a8_a3)
#check a8_a3
#print axioms bit_a8_a3

def check_a8_a4 : Bool := gtNat (A 8) (A 4)
theorem a8_a4 : A 8 > A 4 :=
  Sixteen.strict (i:=4) (j:=8) (by decide) (by decide) (by decide)
theorem bit_a8_a4 : check_a8_a4 = true :=
  asBit (A 8) (A 4) (a8_a4)
#check a8_a4
#print axioms bit_a8_a4

def check_a8_a5 : Bool := gtNat (A 8) (A 5)
theorem a8_a5 : A 8 > A 5 :=
  Sixteen.strict (i:=5) (j:=8) (by decide) (by decide) (by decide)
theorem bit_a8_a5 : check_a8_a5 = true :=
  asBit (A 8) (A 5) (a8_a5)
#check a8_a5
#print axioms bit_a8_a5

def check_a8_a6 : Bool := gtNat (A 8) (A 6)
theorem a8_a6 : A 8 > A 6 :=
  Sixteen.strict (i:=6) (j:=8) (by decide) (by decide) (by decide)
theorem bit_a8_a6 : check_a8_a6 = true :=
  asBit (A 8) (A 6) (a8_a6)
#check a8_a6
#print axioms bit_a8_a6

def check_a8_a7 : Bool := gtNat (A 8) (A 7)
theorem a8_a7 : A 8 > A 7 :=
  Sixteen.strict (i:=7) (j:=8) (by decide) (by decide) (by decide)
theorem bit_a8_a7 : check_a8_a7 = true :=
  asBit (A 8) (A 7) (a8_a7)
#check a8_a7
#print axioms bit_a8_a7

def check_a9_bbb : Bool := gtNat (A 9) (BBB 1000)
theorem a9_bbb : A 9 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 9 (by decide) (by decide))
theorem bit_a9_bbb : check_a9_bbb = true :=
  asBit (A 9) (BBB 1000) (a9_bbb)
#check a9_bbb
#print axioms bit_a9_bbb

def check_a9_tree : Bool := gtNat (A 9) (TREE3)
theorem a9_tree : A 9 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 9 (by decide) (by decide))
theorem bit_a9_tree : check_a9_tree = true :=
  asBit (A 9) (TREE3) (a9_tree)
#check a9_tree
#print axioms bit_a9_tree

def check_a9_r : Bool := gtNat (A 9) (R)
theorem a9_r : A 9 > R :=
  RayoBound.allSixteen 9 (by decide) (by decide)
theorem bit_a9_r : check_a9_r = true :=
  asBit (A 9) (R) (a9_r)
#check a9_r
#print axioms bit_a9_r

def check_a9_a1 : Bool := gtNat (A 9) (A 1)
theorem a9_a1 : A 9 > A 1 :=
  Sixteen.strict (i:=1) (j:=9) (by decide) (by decide) (by decide)
theorem bit_a9_a1 : check_a9_a1 = true :=
  asBit (A 9) (A 1) (a9_a1)
#check a9_a1
#print axioms bit_a9_a1

def check_a9_a2 : Bool := gtNat (A 9) (A 2)
theorem a9_a2 : A 9 > A 2 :=
  Sixteen.strict (i:=2) (j:=9) (by decide) (by decide) (by decide)
theorem bit_a9_a2 : check_a9_a2 = true :=
  asBit (A 9) (A 2) (a9_a2)
#check a9_a2
#print axioms bit_a9_a2

def check_a9_a3 : Bool := gtNat (A 9) (A 3)
theorem a9_a3 : A 9 > A 3 :=
  Sixteen.strict (i:=3) (j:=9) (by decide) (by decide) (by decide)
theorem bit_a9_a3 : check_a9_a3 = true :=
  asBit (A 9) (A 3) (a9_a3)
#check a9_a3
#print axioms bit_a9_a3

def check_a9_a4 : Bool := gtNat (A 9) (A 4)
theorem a9_a4 : A 9 > A 4 :=
  Sixteen.strict (i:=4) (j:=9) (by decide) (by decide) (by decide)
theorem bit_a9_a4 : check_a9_a4 = true :=
  asBit (A 9) (A 4) (a9_a4)
#check a9_a4
#print axioms bit_a9_a4

def check_a9_a5 : Bool := gtNat (A 9) (A 5)
theorem a9_a5 : A 9 > A 5 :=
  Sixteen.strict (i:=5) (j:=9) (by decide) (by decide) (by decide)
theorem bit_a9_a5 : check_a9_a5 = true :=
  asBit (A 9) (A 5) (a9_a5)
#check a9_a5
#print axioms bit_a9_a5

def check_a9_a6 : Bool := gtNat (A 9) (A 6)
theorem a9_a6 : A 9 > A 6 :=
  Sixteen.strict (i:=6) (j:=9) (by decide) (by decide) (by decide)
theorem bit_a9_a6 : check_a9_a6 = true :=
  asBit (A 9) (A 6) (a9_a6)
#check a9_a6
#print axioms bit_a9_a6

def check_a9_a7 : Bool := gtNat (A 9) (A 7)
theorem a9_a7 : A 9 > A 7 :=
  Sixteen.strict (i:=7) (j:=9) (by decide) (by decide) (by decide)
theorem bit_a9_a7 : check_a9_a7 = true :=
  asBit (A 9) (A 7) (a9_a7)
#check a9_a7
#print axioms bit_a9_a7

def check_a9_a8 : Bool := gtNat (A 9) (A 8)
theorem a9_a8 : A 9 > A 8 :=
  Sixteen.strict (i:=8) (j:=9) (by decide) (by decide) (by decide)
theorem bit_a9_a8 : check_a9_a8 = true :=
  asBit (A 9) (A 8) (a9_a8)
#check a9_a8
#print axioms bit_a9_a8

def check_a10_bbb : Bool := gtNat (A 10) (BBB 1000)
theorem a10_bbb : A 10 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 10 (by decide) (by decide))
theorem bit_a10_bbb : check_a10_bbb = true :=
  asBit (A 10) (BBB 1000) (a10_bbb)
#check a10_bbb
#print axioms bit_a10_bbb

def check_a10_tree : Bool := gtNat (A 10) (TREE3)
theorem a10_tree : A 10 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 10 (by decide) (by decide))
theorem bit_a10_tree : check_a10_tree = true :=
  asBit (A 10) (TREE3) (a10_tree)
#check a10_tree
#print axioms bit_a10_tree

def check_a10_r : Bool := gtNat (A 10) (R)
theorem a10_r : A 10 > R :=
  RayoBound.allSixteen 10 (by decide) (by decide)
theorem bit_a10_r : check_a10_r = true :=
  asBit (A 10) (R) (a10_r)
#check a10_r
#print axioms bit_a10_r

def check_a10_a1 : Bool := gtNat (A 10) (A 1)
theorem a10_a1 : A 10 > A 1 :=
  Sixteen.strict (i:=1) (j:=10) (by decide) (by decide) (by decide)
theorem bit_a10_a1 : check_a10_a1 = true :=
  asBit (A 10) (A 1) (a10_a1)
#check a10_a1
#print axioms bit_a10_a1

def check_a10_a2 : Bool := gtNat (A 10) (A 2)
theorem a10_a2 : A 10 > A 2 :=
  Sixteen.strict (i:=2) (j:=10) (by decide) (by decide) (by decide)
theorem bit_a10_a2 : check_a10_a2 = true :=
  asBit (A 10) (A 2) (a10_a2)
#check a10_a2
#print axioms bit_a10_a2

def check_a10_a3 : Bool := gtNat (A 10) (A 3)
theorem a10_a3 : A 10 > A 3 :=
  Sixteen.strict (i:=3) (j:=10) (by decide) (by decide) (by decide)
theorem bit_a10_a3 : check_a10_a3 = true :=
  asBit (A 10) (A 3) (a10_a3)
#check a10_a3
#print axioms bit_a10_a3

def check_a10_a4 : Bool := gtNat (A 10) (A 4)
theorem a10_a4 : A 10 > A 4 :=
  Sixteen.strict (i:=4) (j:=10) (by decide) (by decide) (by decide)
theorem bit_a10_a4 : check_a10_a4 = true :=
  asBit (A 10) (A 4) (a10_a4)
#check a10_a4
#print axioms bit_a10_a4

def check_a10_a5 : Bool := gtNat (A 10) (A 5)
theorem a10_a5 : A 10 > A 5 :=
  Sixteen.strict (i:=5) (j:=10) (by decide) (by decide) (by decide)
theorem bit_a10_a5 : check_a10_a5 = true :=
  asBit (A 10) (A 5) (a10_a5)
#check a10_a5
#print axioms bit_a10_a5

def check_a10_a6 : Bool := gtNat (A 10) (A 6)
theorem a10_a6 : A 10 > A 6 :=
  Sixteen.strict (i:=6) (j:=10) (by decide) (by decide) (by decide)
theorem bit_a10_a6 : check_a10_a6 = true :=
  asBit (A 10) (A 6) (a10_a6)
#check a10_a6
#print axioms bit_a10_a6

def check_a10_a7 : Bool := gtNat (A 10) (A 7)
theorem a10_a7 : A 10 > A 7 :=
  Sixteen.strict (i:=7) (j:=10) (by decide) (by decide) (by decide)
theorem bit_a10_a7 : check_a10_a7 = true :=
  asBit (A 10) (A 7) (a10_a7)
#check a10_a7
#print axioms bit_a10_a7

def check_a10_a8 : Bool := gtNat (A 10) (A 8)
theorem a10_a8 : A 10 > A 8 :=
  Sixteen.strict (i:=8) (j:=10) (by decide) (by decide) (by decide)
theorem bit_a10_a8 : check_a10_a8 = true :=
  asBit (A 10) (A 8) (a10_a8)
#check a10_a8
#print axioms bit_a10_a8

def check_a10_a9 : Bool := gtNat (A 10) (A 9)
theorem a10_a9 : A 10 > A 9 :=
  Sixteen.strict (i:=9) (j:=10) (by decide) (by decide) (by decide)
theorem bit_a10_a9 : check_a10_a9 = true :=
  asBit (A 10) (A 9) (a10_a9)
#check a10_a9
#print axioms bit_a10_a9

def check_a11_bbb : Bool := gtNat (A 11) (BBB 1000)
theorem a11_bbb : A 11 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 11 (by decide) (by decide))
theorem bit_a11_bbb : check_a11_bbb = true :=
  asBit (A 11) (BBB 1000) (a11_bbb)
#check a11_bbb
#print axioms bit_a11_bbb

def check_a11_tree : Bool := gtNat (A 11) (TREE3)
theorem a11_tree : A 11 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 11 (by decide) (by decide))
theorem bit_a11_tree : check_a11_tree = true :=
  asBit (A 11) (TREE3) (a11_tree)
#check a11_tree
#print axioms bit_a11_tree

def check_a11_r : Bool := gtNat (A 11) (R)
theorem a11_r : A 11 > R :=
  RayoBound.allSixteen 11 (by decide) (by decide)
theorem bit_a11_r : check_a11_r = true :=
  asBit (A 11) (R) (a11_r)
#check a11_r
#print axioms bit_a11_r

def check_a11_a1 : Bool := gtNat (A 11) (A 1)
theorem a11_a1 : A 11 > A 1 :=
  Sixteen.strict (i:=1) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a1 : check_a11_a1 = true :=
  asBit (A 11) (A 1) (a11_a1)
#check a11_a1
#print axioms bit_a11_a1

def check_a11_a2 : Bool := gtNat (A 11) (A 2)
theorem a11_a2 : A 11 > A 2 :=
  Sixteen.strict (i:=2) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a2 : check_a11_a2 = true :=
  asBit (A 11) (A 2) (a11_a2)
#check a11_a2
#print axioms bit_a11_a2

def check_a11_a3 : Bool := gtNat (A 11) (A 3)
theorem a11_a3 : A 11 > A 3 :=
  Sixteen.strict (i:=3) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a3 : check_a11_a3 = true :=
  asBit (A 11) (A 3) (a11_a3)
#check a11_a3
#print axioms bit_a11_a3

def check_a11_a4 : Bool := gtNat (A 11) (A 4)
theorem a11_a4 : A 11 > A 4 :=
  Sixteen.strict (i:=4) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a4 : check_a11_a4 = true :=
  asBit (A 11) (A 4) (a11_a4)
#check a11_a4
#print axioms bit_a11_a4

def check_a11_a5 : Bool := gtNat (A 11) (A 5)
theorem a11_a5 : A 11 > A 5 :=
  Sixteen.strict (i:=5) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a5 : check_a11_a5 = true :=
  asBit (A 11) (A 5) (a11_a5)
#check a11_a5
#print axioms bit_a11_a5

def check_a11_a6 : Bool := gtNat (A 11) (A 6)
theorem a11_a6 : A 11 > A 6 :=
  Sixteen.strict (i:=6) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a6 : check_a11_a6 = true :=
  asBit (A 11) (A 6) (a11_a6)
#check a11_a6
#print axioms bit_a11_a6

def check_a11_a7 : Bool := gtNat (A 11) (A 7)
theorem a11_a7 : A 11 > A 7 :=
  Sixteen.strict (i:=7) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a7 : check_a11_a7 = true :=
  asBit (A 11) (A 7) (a11_a7)
#check a11_a7
#print axioms bit_a11_a7

def check_a11_a8 : Bool := gtNat (A 11) (A 8)
theorem a11_a8 : A 11 > A 8 :=
  Sixteen.strict (i:=8) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a8 : check_a11_a8 = true :=
  asBit (A 11) (A 8) (a11_a8)
#check a11_a8
#print axioms bit_a11_a8

def check_a11_a9 : Bool := gtNat (A 11) (A 9)
theorem a11_a9 : A 11 > A 9 :=
  Sixteen.strict (i:=9) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a9 : check_a11_a9 = true :=
  asBit (A 11) (A 9) (a11_a9)
#check a11_a9
#print axioms bit_a11_a9

def check_a11_a10 : Bool := gtNat (A 11) (A 10)
theorem a11_a10 : A 11 > A 10 :=
  Sixteen.strict (i:=10) (j:=11) (by decide) (by decide) (by decide)
theorem bit_a11_a10 : check_a11_a10 = true :=
  asBit (A 11) (A 10) (a11_a10)
#check a11_a10
#print axioms bit_a11_a10

def check_a12_bbb : Bool := gtNat (A 12) (BBB 1000)
theorem a12_bbb : A 12 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 12 (by decide) (by decide))
theorem bit_a12_bbb : check_a12_bbb = true :=
  asBit (A 12) (BBB 1000) (a12_bbb)
#check a12_bbb
#print axioms bit_a12_bbb

def check_a12_tree : Bool := gtNat (A 12) (TREE3)
theorem a12_tree : A 12 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 12 (by decide) (by decide))
theorem bit_a12_tree : check_a12_tree = true :=
  asBit (A 12) (TREE3) (a12_tree)
#check a12_tree
#print axioms bit_a12_tree

def check_a12_r : Bool := gtNat (A 12) (R)
theorem a12_r : A 12 > R :=
  RayoBound.allSixteen 12 (by decide) (by decide)
theorem bit_a12_r : check_a12_r = true :=
  asBit (A 12) (R) (a12_r)
#check a12_r
#print axioms bit_a12_r

def check_a12_a1 : Bool := gtNat (A 12) (A 1)
theorem a12_a1 : A 12 > A 1 :=
  Sixteen.strict (i:=1) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a1 : check_a12_a1 = true :=
  asBit (A 12) (A 1) (a12_a1)
#check a12_a1
#print axioms bit_a12_a1

def check_a12_a2 : Bool := gtNat (A 12) (A 2)
theorem a12_a2 : A 12 > A 2 :=
  Sixteen.strict (i:=2) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a2 : check_a12_a2 = true :=
  asBit (A 12) (A 2) (a12_a2)
#check a12_a2
#print axioms bit_a12_a2

def check_a12_a3 : Bool := gtNat (A 12) (A 3)
theorem a12_a3 : A 12 > A 3 :=
  Sixteen.strict (i:=3) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a3 : check_a12_a3 = true :=
  asBit (A 12) (A 3) (a12_a3)
#check a12_a3
#print axioms bit_a12_a3

def check_a12_a4 : Bool := gtNat (A 12) (A 4)
theorem a12_a4 : A 12 > A 4 :=
  Sixteen.strict (i:=4) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a4 : check_a12_a4 = true :=
  asBit (A 12) (A 4) (a12_a4)
#check a12_a4
#print axioms bit_a12_a4

def check_a12_a5 : Bool := gtNat (A 12) (A 5)
theorem a12_a5 : A 12 > A 5 :=
  Sixteen.strict (i:=5) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a5 : check_a12_a5 = true :=
  asBit (A 12) (A 5) (a12_a5)
#check a12_a5
#print axioms bit_a12_a5

def check_a12_a6 : Bool := gtNat (A 12) (A 6)
theorem a12_a6 : A 12 > A 6 :=
  Sixteen.strict (i:=6) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a6 : check_a12_a6 = true :=
  asBit (A 12) (A 6) (a12_a6)
#check a12_a6
#print axioms bit_a12_a6

def check_a12_a7 : Bool := gtNat (A 12) (A 7)
theorem a12_a7 : A 12 > A 7 :=
  Sixteen.strict (i:=7) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a7 : check_a12_a7 = true :=
  asBit (A 12) (A 7) (a12_a7)
#check a12_a7
#print axioms bit_a12_a7

def check_a12_a8 : Bool := gtNat (A 12) (A 8)
theorem a12_a8 : A 12 > A 8 :=
  Sixteen.strict (i:=8) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a8 : check_a12_a8 = true :=
  asBit (A 12) (A 8) (a12_a8)
#check a12_a8
#print axioms bit_a12_a8

def check_a12_a9 : Bool := gtNat (A 12) (A 9)
theorem a12_a9 : A 12 > A 9 :=
  Sixteen.strict (i:=9) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a9 : check_a12_a9 = true :=
  asBit (A 12) (A 9) (a12_a9)
#check a12_a9
#print axioms bit_a12_a9

def check_a12_a10 : Bool := gtNat (A 12) (A 10)
theorem a12_a10 : A 12 > A 10 :=
  Sixteen.strict (i:=10) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a10 : check_a12_a10 = true :=
  asBit (A 12) (A 10) (a12_a10)
#check a12_a10
#print axioms bit_a12_a10

def check_a12_a11 : Bool := gtNat (A 12) (A 11)
theorem a12_a11 : A 12 > A 11 :=
  Sixteen.strict (i:=11) (j:=12) (by decide) (by decide) (by decide)
theorem bit_a12_a11 : check_a12_a11 = true :=
  asBit (A 12) (A 11) (a12_a11)
#check a12_a11
#print axioms bit_a12_a11

def check_a13_bbb : Bool := gtNat (A 13) (BBB 1000)
theorem a13_bbb : A 13 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 13 (by decide) (by decide))
theorem bit_a13_bbb : check_a13_bbb = true :=
  asBit (A 13) (BBB 1000) (a13_bbb)
#check a13_bbb
#print axioms bit_a13_bbb

def check_a13_tree : Bool := gtNat (A 13) (TREE3)
theorem a13_tree : A 13 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 13 (by decide) (by decide))
theorem bit_a13_tree : check_a13_tree = true :=
  asBit (A 13) (TREE3) (a13_tree)
#check a13_tree
#print axioms bit_a13_tree

def check_a13_r : Bool := gtNat (A 13) (R)
theorem a13_r : A 13 > R :=
  RayoBound.allSixteen 13 (by decide) (by decide)
theorem bit_a13_r : check_a13_r = true :=
  asBit (A 13) (R) (a13_r)
#check a13_r
#print axioms bit_a13_r

def check_a13_a1 : Bool := gtNat (A 13) (A 1)
theorem a13_a1 : A 13 > A 1 :=
  Sixteen.strict (i:=1) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a1 : check_a13_a1 = true :=
  asBit (A 13) (A 1) (a13_a1)
#check a13_a1
#print axioms bit_a13_a1

def check_a13_a2 : Bool := gtNat (A 13) (A 2)
theorem a13_a2 : A 13 > A 2 :=
  Sixteen.strict (i:=2) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a2 : check_a13_a2 = true :=
  asBit (A 13) (A 2) (a13_a2)
#check a13_a2
#print axioms bit_a13_a2

def check_a13_a3 : Bool := gtNat (A 13) (A 3)
theorem a13_a3 : A 13 > A 3 :=
  Sixteen.strict (i:=3) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a3 : check_a13_a3 = true :=
  asBit (A 13) (A 3) (a13_a3)
#check a13_a3
#print axioms bit_a13_a3

def check_a13_a4 : Bool := gtNat (A 13) (A 4)
theorem a13_a4 : A 13 > A 4 :=
  Sixteen.strict (i:=4) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a4 : check_a13_a4 = true :=
  asBit (A 13) (A 4) (a13_a4)
#check a13_a4
#print axioms bit_a13_a4

def check_a13_a5 : Bool := gtNat (A 13) (A 5)
theorem a13_a5 : A 13 > A 5 :=
  Sixteen.strict (i:=5) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a5 : check_a13_a5 = true :=
  asBit (A 13) (A 5) (a13_a5)
#check a13_a5
#print axioms bit_a13_a5

def check_a13_a6 : Bool := gtNat (A 13) (A 6)
theorem a13_a6 : A 13 > A 6 :=
  Sixteen.strict (i:=6) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a6 : check_a13_a6 = true :=
  asBit (A 13) (A 6) (a13_a6)
#check a13_a6
#print axioms bit_a13_a6

def check_a13_a7 : Bool := gtNat (A 13) (A 7)
theorem a13_a7 : A 13 > A 7 :=
  Sixteen.strict (i:=7) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a7 : check_a13_a7 = true :=
  asBit (A 13) (A 7) (a13_a7)
#check a13_a7
#print axioms bit_a13_a7

def check_a13_a8 : Bool := gtNat (A 13) (A 8)
theorem a13_a8 : A 13 > A 8 :=
  Sixteen.strict (i:=8) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a8 : check_a13_a8 = true :=
  asBit (A 13) (A 8) (a13_a8)
#check a13_a8
#print axioms bit_a13_a8

def check_a13_a9 : Bool := gtNat (A 13) (A 9)
theorem a13_a9 : A 13 > A 9 :=
  Sixteen.strict (i:=9) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a9 : check_a13_a9 = true :=
  asBit (A 13) (A 9) (a13_a9)
#check a13_a9
#print axioms bit_a13_a9

def check_a13_a10 : Bool := gtNat (A 13) (A 10)
theorem a13_a10 : A 13 > A 10 :=
  Sixteen.strict (i:=10) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a10 : check_a13_a10 = true :=
  asBit (A 13) (A 10) (a13_a10)
#check a13_a10
#print axioms bit_a13_a10

def check_a13_a11 : Bool := gtNat (A 13) (A 11)
theorem a13_a11 : A 13 > A 11 :=
  Sixteen.strict (i:=11) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a11 : check_a13_a11 = true :=
  asBit (A 13) (A 11) (a13_a11)
#check a13_a11
#print axioms bit_a13_a11

def check_a13_a12 : Bool := gtNat (A 13) (A 12)
theorem a13_a12 : A 13 > A 12 :=
  Sixteen.strict (i:=12) (j:=13) (by decide) (by decide) (by decide)
theorem bit_a13_a12 : check_a13_a12 = true :=
  asBit (A 13) (A 12) (a13_a12)
#check a13_a12
#print axioms bit_a13_a12

def check_a14_bbb : Bool := gtNat (A 14) (BBB 1000)
theorem a14_bbb : A 14 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 14 (by decide) (by decide))
theorem bit_a14_bbb : check_a14_bbb = true :=
  asBit (A 14) (BBB 1000) (a14_bbb)
#check a14_bbb
#print axioms bit_a14_bbb

def check_a14_tree : Bool := gtNat (A 14) (TREE3)
theorem a14_tree : A 14 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 14 (by decide) (by decide))
theorem bit_a14_tree : check_a14_tree = true :=
  asBit (A 14) (TREE3) (a14_tree)
#check a14_tree
#print axioms bit_a14_tree

def check_a14_r : Bool := gtNat (A 14) (R)
theorem a14_r : A 14 > R :=
  RayoBound.allSixteen 14 (by decide) (by decide)
theorem bit_a14_r : check_a14_r = true :=
  asBit (A 14) (R) (a14_r)
#check a14_r
#print axioms bit_a14_r

def check_a14_a1 : Bool := gtNat (A 14) (A 1)
theorem a14_a1 : A 14 > A 1 :=
  Sixteen.strict (i:=1) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a1 : check_a14_a1 = true :=
  asBit (A 14) (A 1) (a14_a1)
#check a14_a1
#print axioms bit_a14_a1

def check_a14_a2 : Bool := gtNat (A 14) (A 2)
theorem a14_a2 : A 14 > A 2 :=
  Sixteen.strict (i:=2) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a2 : check_a14_a2 = true :=
  asBit (A 14) (A 2) (a14_a2)
#check a14_a2
#print axioms bit_a14_a2

def check_a14_a3 : Bool := gtNat (A 14) (A 3)
theorem a14_a3 : A 14 > A 3 :=
  Sixteen.strict (i:=3) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a3 : check_a14_a3 = true :=
  asBit (A 14) (A 3) (a14_a3)
#check a14_a3
#print axioms bit_a14_a3

def check_a14_a4 : Bool := gtNat (A 14) (A 4)
theorem a14_a4 : A 14 > A 4 :=
  Sixteen.strict (i:=4) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a4 : check_a14_a4 = true :=
  asBit (A 14) (A 4) (a14_a4)
#check a14_a4
#print axioms bit_a14_a4

def check_a14_a5 : Bool := gtNat (A 14) (A 5)
theorem a14_a5 : A 14 > A 5 :=
  Sixteen.strict (i:=5) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a5 : check_a14_a5 = true :=
  asBit (A 14) (A 5) (a14_a5)
#check a14_a5
#print axioms bit_a14_a5

def check_a14_a6 : Bool := gtNat (A 14) (A 6)
theorem a14_a6 : A 14 > A 6 :=
  Sixteen.strict (i:=6) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a6 : check_a14_a6 = true :=
  asBit (A 14) (A 6) (a14_a6)
#check a14_a6
#print axioms bit_a14_a6

def check_a14_a7 : Bool := gtNat (A 14) (A 7)
theorem a14_a7 : A 14 > A 7 :=
  Sixteen.strict (i:=7) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a7 : check_a14_a7 = true :=
  asBit (A 14) (A 7) (a14_a7)
#check a14_a7
#print axioms bit_a14_a7

def check_a14_a8 : Bool := gtNat (A 14) (A 8)
theorem a14_a8 : A 14 > A 8 :=
  Sixteen.strict (i:=8) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a8 : check_a14_a8 = true :=
  asBit (A 14) (A 8) (a14_a8)
#check a14_a8
#print axioms bit_a14_a8

def check_a14_a9 : Bool := gtNat (A 14) (A 9)
theorem a14_a9 : A 14 > A 9 :=
  Sixteen.strict (i:=9) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a9 : check_a14_a9 = true :=
  asBit (A 14) (A 9) (a14_a9)
#check a14_a9
#print axioms bit_a14_a9

def check_a14_a10 : Bool := gtNat (A 14) (A 10)
theorem a14_a10 : A 14 > A 10 :=
  Sixteen.strict (i:=10) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a10 : check_a14_a10 = true :=
  asBit (A 14) (A 10) (a14_a10)
#check a14_a10
#print axioms bit_a14_a10

def check_a14_a11 : Bool := gtNat (A 14) (A 11)
theorem a14_a11 : A 14 > A 11 :=
  Sixteen.strict (i:=11) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a11 : check_a14_a11 = true :=
  asBit (A 14) (A 11) (a14_a11)
#check a14_a11
#print axioms bit_a14_a11

def check_a14_a12 : Bool := gtNat (A 14) (A 12)
theorem a14_a12 : A 14 > A 12 :=
  Sixteen.strict (i:=12) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a12 : check_a14_a12 = true :=
  asBit (A 14) (A 12) (a14_a12)
#check a14_a12
#print axioms bit_a14_a12

def check_a14_a13 : Bool := gtNat (A 14) (A 13)
theorem a14_a13 : A 14 > A 13 :=
  Sixteen.strict (i:=13) (j:=14) (by decide) (by decide) (by decide)
theorem bit_a14_a13 : check_a14_a13 = true :=
  asBit (A 14) (A 13) (a14_a13)
#check a14_a13
#print axioms bit_a14_a13

def check_a15_bbb : Bool := gtNat (A 15) (BBB 1000)
theorem a15_bbb : A 15 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 15 (by decide) (by decide))
theorem bit_a15_bbb : check_a15_bbb = true :=
  asBit (A 15) (BBB 1000) (a15_bbb)
#check a15_bbb
#print axioms bit_a15_bbb

def check_a15_tree : Bool := gtNat (A 15) (TREE3)
theorem a15_tree : A 15 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 15 (by decide) (by decide))
theorem bit_a15_tree : check_a15_tree = true :=
  asBit (A 15) (TREE3) (a15_tree)
#check a15_tree
#print axioms bit_a15_tree

def check_a15_r : Bool := gtNat (A 15) (R)
theorem a15_r : A 15 > R :=
  RayoBound.allSixteen 15 (by decide) (by decide)
theorem bit_a15_r : check_a15_r = true :=
  asBit (A 15) (R) (a15_r)
#check a15_r
#print axioms bit_a15_r

def check_a15_a1 : Bool := gtNat (A 15) (A 1)
theorem a15_a1 : A 15 > A 1 :=
  Sixteen.strict (i:=1) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a1 : check_a15_a1 = true :=
  asBit (A 15) (A 1) (a15_a1)
#check a15_a1
#print axioms bit_a15_a1

def check_a15_a2 : Bool := gtNat (A 15) (A 2)
theorem a15_a2 : A 15 > A 2 :=
  Sixteen.strict (i:=2) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a2 : check_a15_a2 = true :=
  asBit (A 15) (A 2) (a15_a2)
#check a15_a2
#print axioms bit_a15_a2

def check_a15_a3 : Bool := gtNat (A 15) (A 3)
theorem a15_a3 : A 15 > A 3 :=
  Sixteen.strict (i:=3) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a3 : check_a15_a3 = true :=
  asBit (A 15) (A 3) (a15_a3)
#check a15_a3
#print axioms bit_a15_a3

def check_a15_a4 : Bool := gtNat (A 15) (A 4)
theorem a15_a4 : A 15 > A 4 :=
  Sixteen.strict (i:=4) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a4 : check_a15_a4 = true :=
  asBit (A 15) (A 4) (a15_a4)
#check a15_a4
#print axioms bit_a15_a4

def check_a15_a5 : Bool := gtNat (A 15) (A 5)
theorem a15_a5 : A 15 > A 5 :=
  Sixteen.strict (i:=5) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a5 : check_a15_a5 = true :=
  asBit (A 15) (A 5) (a15_a5)
#check a15_a5
#print axioms bit_a15_a5

def check_a15_a6 : Bool := gtNat (A 15) (A 6)
theorem a15_a6 : A 15 > A 6 :=
  Sixteen.strict (i:=6) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a6 : check_a15_a6 = true :=
  asBit (A 15) (A 6) (a15_a6)
#check a15_a6
#print axioms bit_a15_a6

def check_a15_a7 : Bool := gtNat (A 15) (A 7)
theorem a15_a7 : A 15 > A 7 :=
  Sixteen.strict (i:=7) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a7 : check_a15_a7 = true :=
  asBit (A 15) (A 7) (a15_a7)
#check a15_a7
#print axioms bit_a15_a7

def check_a15_a8 : Bool := gtNat (A 15) (A 8)
theorem a15_a8 : A 15 > A 8 :=
  Sixteen.strict (i:=8) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a8 : check_a15_a8 = true :=
  asBit (A 15) (A 8) (a15_a8)
#check a15_a8
#print axioms bit_a15_a8

def check_a15_a9 : Bool := gtNat (A 15) (A 9)
theorem a15_a9 : A 15 > A 9 :=
  Sixteen.strict (i:=9) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a9 : check_a15_a9 = true :=
  asBit (A 15) (A 9) (a15_a9)
#check a15_a9
#print axioms bit_a15_a9

def check_a15_a10 : Bool := gtNat (A 15) (A 10)
theorem a15_a10 : A 15 > A 10 :=
  Sixteen.strict (i:=10) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a10 : check_a15_a10 = true :=
  asBit (A 15) (A 10) (a15_a10)
#check a15_a10
#print axioms bit_a15_a10

def check_a15_a11 : Bool := gtNat (A 15) (A 11)
theorem a15_a11 : A 15 > A 11 :=
  Sixteen.strict (i:=11) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a11 : check_a15_a11 = true :=
  asBit (A 15) (A 11) (a15_a11)
#check a15_a11
#print axioms bit_a15_a11

def check_a15_a12 : Bool := gtNat (A 15) (A 12)
theorem a15_a12 : A 15 > A 12 :=
  Sixteen.strict (i:=12) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a12 : check_a15_a12 = true :=
  asBit (A 15) (A 12) (a15_a12)
#check a15_a12
#print axioms bit_a15_a12

def check_a15_a13 : Bool := gtNat (A 15) (A 13)
theorem a15_a13 : A 15 > A 13 :=
  Sixteen.strict (i:=13) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a13 : check_a15_a13 = true :=
  asBit (A 15) (A 13) (a15_a13)
#check a15_a13
#print axioms bit_a15_a13

def check_a15_a14 : Bool := gtNat (A 15) (A 14)
theorem a15_a14 : A 15 > A 14 :=
  Sixteen.strict (i:=14) (j:=15) (by decide) (by decide) (by decide)
theorem bit_a15_a14 : check_a15_a14 = true :=
  asBit (A 15) (A 14) (a15_a14)
#check a15_a14
#print axioms bit_a15_a14

def check_a16_bbb : Bool := gtNat (A 16) (BBB 1000)
theorem a16_bbb : A 16 > BBB 1000 :=
  Nat.lt_trans (SetCoding.rayoBBB) (RayoBound.allSixteen 16 (by decide) (by decide))
theorem bit_a16_bbb : check_a16_bbb = true :=
  asBit (A 16) (BBB 1000) (a16_bbb)
#check a16_bbb
#print axioms bit_a16_bbb

def check_a16_tree : Bool := gtNat (A 16) (TREE3)
theorem a16_tree : A 16 > TREE3 :=
  Nat.lt_trans (BenchmarkOrder.aboveTree (TreeExistence.actual)) (RayoBound.allSixteen 16 (by decide) (by decide))
theorem bit_a16_tree : check_a16_tree = true :=
  asBit (A 16) (TREE3) (a16_tree)
#check a16_tree
#print axioms bit_a16_tree

def check_a16_r : Bool := gtNat (A 16) (R)
theorem a16_r : A 16 > R :=
  RayoBound.allSixteen 16 (by decide) (by decide)
theorem bit_a16_r : check_a16_r = true :=
  asBit (A 16) (R) (a16_r)
#check a16_r
#print axioms bit_a16_r

def check_a16_a1 : Bool := gtNat (A 16) (A 1)
theorem a16_a1 : A 16 > A 1 :=
  Sixteen.strict (i:=1) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a1 : check_a16_a1 = true :=
  asBit (A 16) (A 1) (a16_a1)
#check a16_a1
#print axioms bit_a16_a1

def check_a16_a2 : Bool := gtNat (A 16) (A 2)
theorem a16_a2 : A 16 > A 2 :=
  Sixteen.strict (i:=2) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a2 : check_a16_a2 = true :=
  asBit (A 16) (A 2) (a16_a2)
#check a16_a2
#print axioms bit_a16_a2

def check_a16_a3 : Bool := gtNat (A 16) (A 3)
theorem a16_a3 : A 16 > A 3 :=
  Sixteen.strict (i:=3) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a3 : check_a16_a3 = true :=
  asBit (A 16) (A 3) (a16_a3)
#check a16_a3
#print axioms bit_a16_a3

def check_a16_a4 : Bool := gtNat (A 16) (A 4)
theorem a16_a4 : A 16 > A 4 :=
  Sixteen.strict (i:=4) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a4 : check_a16_a4 = true :=
  asBit (A 16) (A 4) (a16_a4)
#check a16_a4
#print axioms bit_a16_a4

def check_a16_a5 : Bool := gtNat (A 16) (A 5)
theorem a16_a5 : A 16 > A 5 :=
  Sixteen.strict (i:=5) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a5 : check_a16_a5 = true :=
  asBit (A 16) (A 5) (a16_a5)
#check a16_a5
#print axioms bit_a16_a5

def check_a16_a6 : Bool := gtNat (A 16) (A 6)
theorem a16_a6 : A 16 > A 6 :=
  Sixteen.strict (i:=6) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a6 : check_a16_a6 = true :=
  asBit (A 16) (A 6) (a16_a6)
#check a16_a6
#print axioms bit_a16_a6

def check_a16_a7 : Bool := gtNat (A 16) (A 7)
theorem a16_a7 : A 16 > A 7 :=
  Sixteen.strict (i:=7) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a7 : check_a16_a7 = true :=
  asBit (A 16) (A 7) (a16_a7)
#check a16_a7
#print axioms bit_a16_a7

def check_a16_a8 : Bool := gtNat (A 16) (A 8)
theorem a16_a8 : A 16 > A 8 :=
  Sixteen.strict (i:=8) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a8 : check_a16_a8 = true :=
  asBit (A 16) (A 8) (a16_a8)
#check a16_a8
#print axioms bit_a16_a8

def check_a16_a9 : Bool := gtNat (A 16) (A 9)
theorem a16_a9 : A 16 > A 9 :=
  Sixteen.strict (i:=9) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a9 : check_a16_a9 = true :=
  asBit (A 16) (A 9) (a16_a9)
#check a16_a9
#print axioms bit_a16_a9

def check_a16_a10 : Bool := gtNat (A 16) (A 10)
theorem a16_a10 : A 16 > A 10 :=
  Sixteen.strict (i:=10) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a10 : check_a16_a10 = true :=
  asBit (A 16) (A 10) (a16_a10)
#check a16_a10
#print axioms bit_a16_a10

def check_a16_a11 : Bool := gtNat (A 16) (A 11)
theorem a16_a11 : A 16 > A 11 :=
  Sixteen.strict (i:=11) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a11 : check_a16_a11 = true :=
  asBit (A 16) (A 11) (a16_a11)
#check a16_a11
#print axioms bit_a16_a11

def check_a16_a12 : Bool := gtNat (A 16) (A 12)
theorem a16_a12 : A 16 > A 12 :=
  Sixteen.strict (i:=12) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a12 : check_a16_a12 = true :=
  asBit (A 16) (A 12) (a16_a12)
#check a16_a12
#print axioms bit_a16_a12

def check_a16_a13 : Bool := gtNat (A 16) (A 13)
theorem a16_a13 : A 16 > A 13 :=
  Sixteen.strict (i:=13) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a13 : check_a16_a13 = true :=
  asBit (A 16) (A 13) (a16_a13)
#check a16_a13
#print axioms bit_a16_a13

def check_a16_a14 : Bool := gtNat (A 16) (A 14)
theorem a16_a14 : A 16 > A 14 :=
  Sixteen.strict (i:=14) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a14 : check_a16_a14 = true :=
  asBit (A 16) (A 14) (a16_a14)
#check a16_a14
#print axioms bit_a16_a14

def check_a16_a15 : Bool := gtNat (A 16) (A 15)
theorem a16_a15 : A 16 > A 15 :=
  Sixteen.strict (i:=15) (j:=16) (by decide) (by decide) (by decide)
theorem bit_a16_a15 : check_a16_a15 = true :=
  asBit (A 16) (A 15) (a16_a15)
#check a16_a15
#print axioms bit_a16_a15

def checks : List Bool :=
  [check_bbb_tree,
   check_r_bbb,
   check_r_tree,
   check_a1_bbb,
   check_a1_tree,
   check_a1_r,
   check_a2_bbb,
   check_a2_tree,
   check_a2_r,
   check_a2_a1,
   check_a3_bbb,
   check_a3_tree,
   check_a3_r,
   check_a3_a1,
   check_a3_a2,
   check_a4_bbb,
   check_a4_tree,
   check_a4_r,
   check_a4_a1,
   check_a4_a2,
   check_a4_a3,
   check_a5_bbb,
   check_a5_tree,
   check_a5_r,
   check_a5_a1,
   check_a5_a2,
   check_a5_a3,
   check_a5_a4,
   check_a6_bbb,
   check_a6_tree,
   check_a6_r,
   check_a6_a1,
   check_a6_a2,
   check_a6_a3,
   check_a6_a4,
   check_a6_a5,
   check_a7_bbb,
   check_a7_tree,
   check_a7_r,
   check_a7_a1,
   check_a7_a2,
   check_a7_a3,
   check_a7_a4,
   check_a7_a5,
   check_a7_a6,
   check_a8_bbb,
   check_a8_tree,
   check_a8_r,
   check_a8_a1,
   check_a8_a2,
   check_a8_a3,
   check_a8_a4,
   check_a8_a5,
   check_a8_a6,
   check_a8_a7,
   check_a9_bbb,
   check_a9_tree,
   check_a9_r,
   check_a9_a1,
   check_a9_a2,
   check_a9_a3,
   check_a9_a4,
   check_a9_a5,
   check_a9_a6,
   check_a9_a7,
   check_a9_a8,
   check_a10_bbb,
   check_a10_tree,
   check_a10_r,
   check_a10_a1,
   check_a10_a2,
   check_a10_a3,
   check_a10_a4,
   check_a10_a5,
   check_a10_a6,
   check_a10_a7,
   check_a10_a8,
   check_a10_a9,
   check_a11_bbb,
   check_a11_tree,
   check_a11_r,
   check_a11_a1,
   check_a11_a2,
   check_a11_a3,
   check_a11_a4,
   check_a11_a5,
   check_a11_a6,
   check_a11_a7,
   check_a11_a8,
   check_a11_a9,
   check_a11_a10,
   check_a12_bbb,
   check_a12_tree,
   check_a12_r,
   check_a12_a1,
   check_a12_a2,
   check_a12_a3,
   check_a12_a4,
   check_a12_a5,
   check_a12_a6,
   check_a12_a7,
   check_a12_a8,
   check_a12_a9,
   check_a12_a10,
   check_a12_a11,
   check_a13_bbb,
   check_a13_tree,
   check_a13_r,
   check_a13_a1,
   check_a13_a2,
   check_a13_a3,
   check_a13_a4,
   check_a13_a5,
   check_a13_a6,
   check_a13_a7,
   check_a13_a8,
   check_a13_a9,
   check_a13_a10,
   check_a13_a11,
   check_a13_a12,
   check_a14_bbb,
   check_a14_tree,
   check_a14_r,
   check_a14_a1,
   check_a14_a2,
   check_a14_a3,
   check_a14_a4,
   check_a14_a5,
   check_a14_a6,
   check_a14_a7,
   check_a14_a8,
   check_a14_a9,
   check_a14_a10,
   check_a14_a11,
   check_a14_a12,
   check_a14_a13,
   check_a15_bbb,
   check_a15_tree,
   check_a15_r,
   check_a15_a1,
   check_a15_a2,
   check_a15_a3,
   check_a15_a4,
   check_a15_a5,
   check_a15_a6,
   check_a15_a7,
   check_a15_a8,
   check_a15_a9,
   check_a15_a10,
   check_a15_a11,
   check_a15_a12,
   check_a15_a13,
   check_a15_a14,
   check_a16_bbb,
   check_a16_tree,
   check_a16_r,
   check_a16_a1,
   check_a16_a2,
   check_a16_a3,
   check_a16_a4,
   check_a16_a5,
   check_a16_a6,
   check_a16_a7,
   check_a16_a8,
   check_a16_a9,
   check_a16_a10,
   check_a16_a11,
   check_a16_a12,
   check_a16_a13,
   check_a16_a14,
   check_a16_a15]

theorem pairCount : checks.length = 171 := by rfl

theorem allTrue : checks = List.replicate 171 true := by
  unfold checks
  simp only [bit_bbb_tree,
    bit_r_bbb,
    bit_r_tree,
    bit_a1_bbb,
    bit_a1_tree,
    bit_a1_r,
    bit_a2_bbb,
    bit_a2_tree,
    bit_a2_r,
    bit_a2_a1,
    bit_a3_bbb,
    bit_a3_tree,
    bit_a3_r,
    bit_a3_a1,
    bit_a3_a2,
    bit_a4_bbb,
    bit_a4_tree,
    bit_a4_r,
    bit_a4_a1,
    bit_a4_a2,
    bit_a4_a3,
    bit_a5_bbb,
    bit_a5_tree,
    bit_a5_r,
    bit_a5_a1,
    bit_a5_a2,
    bit_a5_a3,
    bit_a5_a4,
    bit_a6_bbb,
    bit_a6_tree,
    bit_a6_r,
    bit_a6_a1,
    bit_a6_a2,
    bit_a6_a3,
    bit_a6_a4,
    bit_a6_a5,
    bit_a7_bbb,
    bit_a7_tree,
    bit_a7_r,
    bit_a7_a1,
    bit_a7_a2,
    bit_a7_a3,
    bit_a7_a4,
    bit_a7_a5,
    bit_a7_a6,
    bit_a8_bbb,
    bit_a8_tree,
    bit_a8_r,
    bit_a8_a1,
    bit_a8_a2,
    bit_a8_a3,
    bit_a8_a4,
    bit_a8_a5,
    bit_a8_a6,
    bit_a8_a7,
    bit_a9_bbb,
    bit_a9_tree,
    bit_a9_r,
    bit_a9_a1,
    bit_a9_a2,
    bit_a9_a3,
    bit_a9_a4,
    bit_a9_a5,
    bit_a9_a6,
    bit_a9_a7,
    bit_a9_a8,
    bit_a10_bbb,
    bit_a10_tree,
    bit_a10_r,
    bit_a10_a1,
    bit_a10_a2,
    bit_a10_a3,
    bit_a10_a4,
    bit_a10_a5,
    bit_a10_a6,
    bit_a10_a7,
    bit_a10_a8,
    bit_a10_a9,
    bit_a11_bbb,
    bit_a11_tree,
    bit_a11_r,
    bit_a11_a1,
    bit_a11_a2,
    bit_a11_a3,
    bit_a11_a4,
    bit_a11_a5,
    bit_a11_a6,
    bit_a11_a7,
    bit_a11_a8,
    bit_a11_a9,
    bit_a11_a10,
    bit_a12_bbb,
    bit_a12_tree,
    bit_a12_r,
    bit_a12_a1,
    bit_a12_a2,
    bit_a12_a3,
    bit_a12_a4,
    bit_a12_a5,
    bit_a12_a6,
    bit_a12_a7,
    bit_a12_a8,
    bit_a12_a9,
    bit_a12_a10,
    bit_a12_a11,
    bit_a13_bbb,
    bit_a13_tree,
    bit_a13_r,
    bit_a13_a1,
    bit_a13_a2,
    bit_a13_a3,
    bit_a13_a4,
    bit_a13_a5,
    bit_a13_a6,
    bit_a13_a7,
    bit_a13_a8,
    bit_a13_a9,
    bit_a13_a10,
    bit_a13_a11,
    bit_a13_a12,
    bit_a14_bbb,
    bit_a14_tree,
    bit_a14_r,
    bit_a14_a1,
    bit_a14_a2,
    bit_a14_a3,
    bit_a14_a4,
    bit_a14_a5,
    bit_a14_a6,
    bit_a14_a7,
    bit_a14_a8,
    bit_a14_a9,
    bit_a14_a10,
    bit_a14_a11,
    bit_a14_a12,
    bit_a14_a13,
    bit_a15_bbb,
    bit_a15_tree,
    bit_a15_r,
    bit_a15_a1,
    bit_a15_a2,
    bit_a15_a3,
    bit_a15_a4,
    bit_a15_a5,
    bit_a15_a6,
    bit_a15_a7,
    bit_a15_a8,
    bit_a15_a9,
    bit_a15_a10,
    bit_a15_a11,
    bit_a15_a12,
    bit_a15_a13,
    bit_a15_a14,
    bit_a16_bbb,
    bit_a16_tree,
    bit_a16_r,
    bit_a16_a1,
    bit_a16_a2,
    bit_a16_a3,
    bit_a16_a4,
    bit_a16_a5,
    bit_a16_a6,
    bit_a16_a7,
    bit_a16_a8,
    bit_a16_a9,
    bit_a16_a10,
    bit_a16_a11,
    bit_a16_a12,
    bit_a16_a13,
    bit_a16_a14,
    bit_a16_a15]
  rfl

#print axioms pairCount
#print axioms allTrue
end
end PairwiseNumbers
