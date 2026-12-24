import TreeLayout
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

set_option maxHeartbeats 90000
theorem align {p q : Nat} {x y z : RAM} (g : Run p x q y) (e : y=z) : Run p x q z := e ▸ g
def byValue (z : RAM) := {z with a:=0,k:=0,fv:=dig z.mem z.v}
theorem lookupV (z : RAM) (h : Ready z) :
    Run 97 z 104 {byValue z with a:=dig z.mem z.v,k:=z.fu} := by
  refine Run.trans ((add_v _).normal (p:=97) rfl (by decide) (by decide)) ?_
  refine Run.trans ((read _ (by exact h.1)).normal (p:=98) rfl (by decide) (by decide)) ?_
  refine Run.trans (short_fv _) ?_
  simp only [Nat.zero_add,h.2]
  refine Run.trans ((add_fu _).normal (p:=101) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=102) rfl (by decide) (by decide)) ?_
  simp only [byValue,dig,Nat.zero_add]
  refine align ((add_fv _).normal (p:=103) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add]

theorem clash (z : RAM) (h : Ready z) (eq : dig z.mem z.v = z.fu) :
    Run 97 z 129 (byValue z) := by
  refine Run.trans (lookupV z h) ?_
  refine Run.trans (testNo (matchPair _) (p:=104) rfl (by decide) (by decide)
    (by exact decide_eq_false (fun a => a eq))) ?_
  exact runJump (p:=105) (q:=129) rfl (by decide) _

def firstArgs (z : RAM) := {byValue z with x:=z.u,y:=z.v,h:=z.i}
theorem firstPair (z : RAM) (h : Ready z) (ne : dig z.mem z.v ≠ z.fu) :
    Run 97 z 112 (firstArgs z) := by
  refine Run.trans (lookupV z h) ?_
  refine Run.trans (testYes (matchPair _) (p:=104) rfl (by decide) (by decide)
    (by exact decide_eq_true ne)) ?_
  refine Run.trans ((add_u _).normal (p:=106) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_x _).normal (p:=107) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_v _).normal (p:=108) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_y _).normal (p:=109) rfl (by decide) (by decide)) ?_
  simp only [clearAK,byValue,Nat.zero_add]
  refine Run.trans ((add_i _).normal (p:=110) rfl (by decide) (by decide)) ?_
  simp only [firstArgs,byValue,Nat.zero_add]
  exact (put_h _).normal (p:=111) rfl (by decide) (by decide)

def joinS (z : RAM) := joint (par z.mem z.n z.i) z.u z.v
def joinT (z : RAM) := joint (par z.mem z.n z.j) z.fu (dig z.mem z.v)
def imageS (z : RAM) := dig z.mem (joinS z)
def secondArgs (z : RAM) := {byValue z with x:=z.fu,y:=dig z.mem z.v,h:=z.j,p:=imageS z}
theorem firstMeet (z : RAM) (h : Ready z) (v : parentOK (par z.mem z.n z.i) z.n)
    (a : z.u < z.n) (b : z.v < z.n) :
    Run 112 (firstArgs z) 122 (secondArgs z) := by
  have f := meet (firstArgs z) ⟨h.1,rfl⟩ z.n v a b
  refine Run.trans (f.normal (p:=112) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_x _).normal (p:=113) rfl (by decide) (by decide)) ?_
  refine Run.trans ((read _ (by exact h.1)).normal (p:=114) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_p _).normal (p:=115) rfl (by decide) (by decide)) ?_
  simp only [metState,firstArgs,byValue,Nat.zero_add]
  refine Run.trans ((add_fu _).normal (p:=116) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_x _).normal (p:=117) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_fv _).normal (p:=118) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_y _).normal (p:=119) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add]
  refine Run.trans ((add_j _).normal (p:=120) rfl (by decide) (by decide)) ?_
  simp only [secondArgs,byValue,joinS,dig,imageS,Nat.zero_add]
  exact (put_h _).normal (p:=121) rfl (by decide) (by decide)

def finalPair (z : RAM) := metState (secondArgs z) (joinT z)
theorem secondMeet (z : RAM) (h : Ready z) (v : parentOK (par z.mem z.n z.j) z.n)
    (a : z.fu < z.n) (b : dig z.mem z.v < z.n) :
    Run 122 (secondArgs z) 126 {finalPair z with a:=imageS z,k:=joinT z} := by
  have f := meet (secondArgs z) ⟨h.1,rfl⟩ z.n v a b
  refine Run.trans (f.normal (p:=122) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_x _).normal (p:=123) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=124) rfl (by decide) (by decide)) ?_
  simp only [metState,secondArgs,byValue,finalPair,joinT,Nat.zero_add]
  refine align ((add_p _).normal (p:=125) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add]

theorem agrees (z : RAM) (e : imageS z = joinT z) :
    Run 126 {finalPair z with a:=imageS z,k:=joinT z} 95 (finalPair z) := by
  refine Run.trans (testYes (mismatch _) (p:=126) rfl (by decide) (by decide)
    (by exact decide_eq_true e)) ?_
  exact runJump (p:=128) (q:=95) rfl (by decide) _
theorem fails (z : RAM) (e : imageS z ≠ joinT z) :
    Run 126 {finalPair z with a:=imageS z,k:=joinT z} 129 (finalPair z) := by
  refine Run.trans (testNo (mismatch _) (p:=126) rfl (by decide) (by decide)
    (by exact decide_eq_false e)) ?_
  exact runJump (p:=127) (q:=129) rfl (by decide) _

def byColor (z : RAM) := {z with a:=0,k:=0,fu:=dig z.mem z.u,p:=hue (dig z.mem) z.i z.u}
def colorT (z : RAM) := hue (dig z.mem) z.j (dig z.mem z.u)
theorem colorPair (z : RAM) (h : Ready z) :
    Run 76 z 91 {byColor z with a:=colorT z,k:=hue (dig z.mem) z.i z.u} := by
  refine Run.trans ((add_u _).normal (p:=76) rfl (by decide) (by decide)) ?_
  refine Run.trans ((read _ (by exact h.1)).normal (p:=77) rfl (by decide) (by decide)) ?_
  refine Run.trans (short_fu _) ?_
  simp only [h.2,Nat.zero_add]
  refine Run.trans ((add_i _).normal (p:=80) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_u _).normal (p:=81) rfl (by decide) (by decide)) ?_
  refine Run.trans (inc_a _ (p:=82) rfl (by decide)) ?_
  refine Run.trans ((read _ (by exact h.1)).normal (p:=83) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_p _).normal (p:=84) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add]
  refine Run.trans ((add_p _).normal (p:=85) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=86) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_j _).normal (p:=87) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_fu _).normal (p:=88) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add]
  refine Run.trans (inc_a _ (p:=89) rfl (by decide)) ?_
  exact (read _ (by exact h.1)).normal (p:=90) rfl (by decide) (by decide)
theorem mismatchColor (z : RAM) (h : Ready z)
    (e : ¬ColorAt (dig z.mem) z.i z.j (dig z.mem) z.u) :
    Run 76 z 129 (byColor z) := by
  refine Run.trans (colorPair z h) ?_
  refine Run.trans (testNo (mismatch _) (p:=91) rfl (by decide) (by decide)
    (by exact decide_eq_false (fun a => e a.symm))) ?_
  exact runJump (p:=92) (q:=129) rfl (by decide) _
theorem sameColor (z : RAM) (h : Ready z)
    (e : ColorAt (dig z.mem) z.i z.j (dig z.mem) z.u) :
    Run 76 z 95 {byColor z with v:=z.u} := by
  refine Run.trans (colorPair z h) ?_
  refine Run.trans (testYes (mismatch _) (p:=91) rfl (by decide) (by decide)
    (by exact decide_eq_true (Eq.symm e))) ?_
  refine Run.trans ((add_u _).normal (p:=93) rfl (by decide) (by decide)) ?_
  simp only [clearAK,byColor,Nat.zero_add]
  exact (put_v _).normal (p:=94) rfl (by decide) (by decide)

end Ops
#print axioms Ops.firstMeet
#print axioms Ops.secondMeet
#print axioms Ops.sameColor

end TreeTape
