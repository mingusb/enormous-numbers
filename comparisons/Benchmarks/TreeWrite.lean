import TreeTests
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
def dig (f : Mem) (i : Nat) := f (2*i)
def cap (f : Mem) (i : Nat) := f (2*i+1)
def enterCell (f : Mem) (i val : Nat) := wr (wr f (2*i) 0) (2*i+1) val

theorem testYes {p q : Nat} {z y : RAM} {b : Bool} (m : Proc q z b y)
    (e : opAt p = .call q) (ok : q < 333) (t : p+2 < 333)
    (a : b = true) : Run p z (p+2) y := by subst b; exact m.skip e ok t
theorem testNo {p q : Nat} {z y : RAM} {b : Bool} (m : Proc q z b y)
    (e : opAt p = .call q) (ok : q < 333) (t : p+1 < 333)
    (a : b = false) : Run p z (p+1) y := by subst b; exact m.normal e ok t

theorem append (z : RAM) (h : RAMIdle z) : Proc 204 z false
    {z with p:=z.a,a:=0,l:=z.l+1,mem:=enterCell z.mem z.l z.a} := by
  refine Run.proc ((put_p _).normal (p:=204) rfl (by decide) (by decide)) ?_
  refine Run.proc ((add_l _).normal (p:=205) rfl (by decide) (by decide)) ?_
  refine Run.proc (atIndex (p:=206) rfl (by decide) _ h) ?_
  refine Run.proc (clear_cell _ (p:=207) rfl rfl rfl (by decide)) ?_
  refine Run.proc (slide _ (p:=210) rfl (by decide)) ?_
  refine Run.proc ((add_p _).normal (p:=211) rfl (by decide) (by decide)) ?_
  refine Run.proc ((put_cell _).normal (p:=212) rfl (by decide) (by decide)) ?_
  refine Run.proc (retreat _ (p:=213) rfl (by decide) (by simp only [RAM.edit]; omega)) ?_
  refine Run.proc ((home _ (by simp only [RAM.edit]; omega)).normal (p:=214) rfl (by decide) (by decide)) ?_
  refine Run.proc (inc_l _ (p:=215) rfl (by decide)) ?_
  simp only [RAM.edit,Nat.zero_add,Nat.add_sub_cancel,h.1,h.2,enterCell]
  exact procRet (p:=216) (b:=false) rfl _

end Ops
#print axioms Ops.append

end TreeTape
