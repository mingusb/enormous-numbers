import TreeMeet
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

set_option maxHeartbeats 140000

def putD (f : Mem) (i val : Nat) := wr f (2*i) val
def bumped (z : RAM) (w : Nat) (f : Mem) := {z with a:=0,c:=0,pos:=0,k:=0,w:=w,mem:=f}
def probe (z : RAM) (w : Nat) :=
  {z with w:=w,a:=cap z.mem w,k:=dig z.mem w,c:=2*w,pos:=w}

theorem exhausted (z : RAM) (h : Ready z) (e : z.w=z.v) :
    Proc 154 z true (bumped z z.w z.mem) := by
  refine Run.proc ((add_v _).normal (p:=154) rfl (by decide) (by decide)) ?_
  refine Run.proc ((put_k _).normal (p:=155) rfl (by decide) (by decide)) ?_
  refine Run.proc ((add_w _).normal (p:=156) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add,h.2]
  refine Run.proc (testNo (matchPair _) (p:=157) rfl (by decide) (by decide) (by dsimp; exact decide_eq_false (fun ne => ne e))) ?_
  refine Run.proc (runJump (q:=178) (p:=158) rfl (by decide) _) ?_
  simp only [bumped,clearAK,h.1.1,h.1.2]
  exact procRet rfl _

theorem openDigit (z : RAM) (h : Ready z) (e : z.v<z.w) :
    Run 154 z 168 (probe z (z.w-1)) := by
  refine Run.trans ((add_v _).normal (p:=154) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=155) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_w _).normal (p:=156) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add,h.2]
  refine Run.trans (testYes (matchPair _) (p:=157) rfl (by decide) (by decide) (by dsimp; exact decide_eq_true (Nat.ne_of_gt e))) ?_
  refine Run.trans (dec_w _ (p:=159) rfl (by decide) (by exact Nat.lt_of_le_of_lt (Nat.zero_le _) e)) ?_
  refine Run.trans ((add_w _).normal (p:=161) rfl (by decide) (by decide)) ?_
  refine Run.trans (atIndex (p:=162) rfl (by decide) _ (by exact h.1)) ?_
  refine Run.trans ((add_cell _).normal (p:=163) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=164) rfl (by decide) (by decide)) ?_
  simp only [clearAK,Nat.zero_add,RAM.cell]
  refine Run.trans (slide _ (p:=165) rfl (by decide)) ?_
  refine Run.trans ((add_cell _).normal (p:=166) rfl (by decide) (by decide)) ?_
  simp only [probe,dig,cap,Nat.zero_add,RAM.cell]
  exact retreat _ (p:=167) rfl (by decide) (by dsimp; omega)

theorem bumpInc (z : RAM) (h : Ready z) (e : z.v < z.w)
    (lt : dig z.mem (z.w-1) < cap z.mem (z.w-1)) :
    Proc 154 z false (bumped z (z.w-1) (putD z.mem (z.w-1) (dig z.mem (z.w-1)+1))) := by
  refine Run.proc (openDigit z h e) ?_
  refine Run.proc (testYes (matchPair _) (p:=168) rfl (by decide) (by decide) (decide_eq_true (Nat.ne_of_gt lt))) ?_
  refine Run.proc (inc_cell _ (p:=170) rfl (by decide)) ?_
  refine Run.proc ((home _ (by rfl)).normal (p:=171) rfl (by decide) (by decide)) ?_
  simp only [bumped,probe,putD,dig,clearAK,RAM.edit,RAM.cell]
  exact procRet rfl _

theorem bumpNext (z : RAM) (h : Ready z) (e : z.v < z.w)
    (eq : dig z.mem (z.w-1) = cap z.mem (z.w-1)) :
    Run 154 z 154 (bumped z (z.w-1) (putD z.mem (z.w-1) 0)) := by
  refine Run.trans (openDigit z h e) ?_
  refine Run.trans (testNo (matchPair _) (p:=168) rfl (by decide) (by decide) (decide_eq_false (fun ne => ne eq.symm))) ?_
  refine Run.trans (runJump (q:=173) (p:=169) rfl (by decide) _) ?_
  refine Run.trans (clear_cell _ (p:=173) rfl rfl rfl (by decide)) ?_
  refine Run.trans ((home _ (by rfl)).normal (p:=176) rfl (by decide) (by decide)) ?_
  simp only [bumped,probe,putD,dig,clearAK,RAM.edit,RAM.cell]
  exact runJump (p:=177) (q:=154) rfl (by decide) _

end Ops
#print axioms Ops.bumpNext
#print axioms Ops.bumpInc

end TreeTape
