import TreeTrial
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

set_option maxHeartbeats 170000
def beginStage (z : RAM) := {z with a:=0,n:=z.n+1,l:=z.n+1,d:=width (z.n+1),i:=0}
theorem bootStage (z : RAM) (h : Ready z) : Run 0 z 10 (beginStage z) := by
  refine Run.trans (inc_n _ (p:=0) rfl (by decide)) ?_
  refine Run.trans ((add_n _).normal (p:=1) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_n _).normal (p:=2) rfl (by decide) (by decide)) ?_
  refine Run.trans (inc_a _ (p:=3) rfl (by decide)) ?_
  refine Run.trans (short_d _) ?_
  simp only [h.2,Nat.zero_add]
  refine Run.trans ((add_n _).normal (p:=6) rfl (by decide) (by decide)) ?_
  refine Run.trans (short_l _) ?_
  simp only [Nat.zero_add,beginStage,width]
  exact (put_i _).normal (p:=9) rfl (by decide) (by decide)

def fill (z : RAM) (a : Nat) :=
  {z with a:=0,p:=a,l:=z.l+1,mem:=enterCell z.mem z.l a}
theorem makeSize (z : RAM) (h : Ready z) :
    Run 10 z 14 {(fill z z.i) with u:=z.n} := by
  refine Run.trans ((add_i _).normal (p:=10) rfl (by decide) (by decide)) ?_
  refine Run.trans ((append _ (by exact h.1)).normal (p:=11) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_n _).normal (p:=12) rfl (by decide) (by decide)) ?_
  simp only [fill,h.2,Nat.zero_add]
  exact (put_u _).normal (p:=13) rfl (by decide) (by decide)
theorem makeColor (z : RAM) (h : Ready z) (ok : z.u>0) :
    Run 14 z 14 {(fill z 2) with u:=z.u-1} := by
  refine Run.trans (dec_u _ (p:=14) rfl (by decide) (by exact ok)) ?_
  refine Run.trans (inc_a _ (p:=16) rfl (by decide)) ?_
  refine Run.trans (inc_a _ (p:=17) rfl (by decide)) ?_
  refine Run.trans ((append _ (by exact h.1)).normal (p:=18) rfl (by decide) (by decide)) ?_
  simp only [fill,h.2]
  exact runJump (p:=19) (q:=14) rfl (by decide) _
theorem colorsDone (z : RAM) (h : Ready z) (eq : z.u=0) :
    Run 14 z 21 {z with u:=0,a:=0} := by
  refine Run.trans (zero_u _ (p:=14) rfl (by decide) (by exact eq)) ?_
  refine Run.trans (runJump (q:=20) (p:=15) rfl (by decide) _) ?_
  refine align ((put_u _).normal (p:=20) rfl (by decide) (by decide)) ?_
  simp only [h.2]

theorem pred (z : RAM) (h : Ready z) : Run 21 z 24 {z with a:=z.u-1} := by
  refine Run.trans ((add_u _).normal (p:=21) rfl (by decide) (by decide)) ?_
  simp only [h.2,Nat.zero_add]
  by_cases e : z.u=0
  · refine Run.trans (zero_a _ (p:=22) rfl (by decide) (by exact e)) ?_
    refine align (runJump (p:=23) (q:=24) rfl (by decide) _) ?_
    simp only [e,Nat.zero_sub]
  exact dec_a _ (p:=22) rfl (by decide) (by change z.u>0;omega)

def nextParent (z : RAM) := {(fill z (z.u-1)) with u:=z.u+1,k:=0}
theorem makeParent (z : RAM) (h : Ready z) :
    Run 21 z 29 {nextParent z with a:=z.u+1,k:=z.n} := by
  refine Run.trans (pred z h) ?_
  refine Run.trans ((append _ (by exact h.1)).normal (p:=24) rfl (by decide) (by decide)) ?_
  refine Run.trans (inc_u _ (p:=25) rfl (by decide)) ?_
  refine Run.trans ((add_n _).normal (p:=26) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=27) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add,nextParent,fill]
  refine align ((add_u _).normal (p:=28) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add]
theorem anotherParent (z : RAM) (h : Ready z) (lt : z.u+1 < z.n) : Run 21 z 21 (nextParent z) := by
  refine Run.trans (makeParent z h) ?_
  refine Run.trans (testNo (mismatch _) (p:=29) rfl (by decide) (by decide)
    (by exact decide_eq_false (Nat.ne_of_lt lt))) ?_
  exact runJump (p:=30) (q:=21) rfl (by decide) _
theorem lastParent (z : RAM) (h : Ready z) (eq : z.u+1 = z.n) : Run 21 z 31 (nextParent z) := by
  refine Run.trans (makeParent z h) ?_
  exact testYes (mismatch _) (p:=29) rfl (by decide) (by decide) (by exact decide_eq_true eq)

def nextTree (z : RAM) := {z with i:=z.i+1,k:=0,a:=0}
theorem afterTree (z : RAM) (h : Ready z) :
    Run 31 z 35 {nextTree z with a:=z.i+1,k:=z.n} := by
  refine Run.trans (inc_i _ (p:=31) rfl (by decide)) ?_
  refine Run.trans ((add_n _).normal (p:=32) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=33) rfl (by decide) (by decide)) ?_
  refine align ((add_i _).normal (p:=34) rfl (by decide) (by decide)) ?_
  simp only [h.2,Nat.zero_add,nextTree]
theorem anotherTree (z : RAM) (h : Ready z) (lt : z.i+1 < z.n) : Run 31 z 10 (nextTree z) := by
  refine Run.trans (afterTree z h) ?_
  refine Run.trans (testNo (mismatch _) (p:=35) rfl (by decide) (by decide)
    (by exact decide_eq_false (Nat.ne_of_lt lt))) ?_
  exact runJump (p:=36) (q:=10) rfl (by decide) _
theorem lastTree (z : RAM) (h : Ready z) (eq : z.i+1 = z.n) : Run 31 z 37 (nextTree z) := by
  refine Run.trans (afterTree z h) ?_
  exact testYes (mismatch _) (p:=35) rfl (by decide) (by decide) (by exact decide_eq_true eq)

end Ops
#print axioms Ops.bootStage
#print axioms Ops.makeColor
#print axioms Ops.lastParent
#print axioms Ops.lastTree

end TreeTape
