import TreeCell
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops

theorem seek (z : RAM) :
    Proc 221 z false {z with a:=0,c:=z.c+2*z.a,pos:=z.pos+z.a} := by
  induction h : z.a generalizing z with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    have eq : {z with a:=0} = z := by rw [← h]
    rw [eq]
    exact (zero_a z (p:=221) rfl (by decide) h).proc
      ((runJump (p:=222) (q:=227) rfl (by decide) _).proc (procRet rfl _))
  | succ n ih =>
    let y := {z with a:=z.a-1,pos:=z.pos+1,c:=z.c+1+1}
    have r := ih y (by simp [y,h])
    have a : y.c + 2*n = z.c+2*(n+1) := by unfold y; dsimp; omega
    have b : y.pos+n = z.pos+(n+1) := by unfold y; dsimp; omega
    rw [a,b] at r
    exact (dec_a z (p:=221) rfl (by decide) (by omega)).proc
      ((inc_pos _ (p:=223) rfl (by decide)).proc
      ((slide _ (p:=224) rfl (by decide)).proc
      ((slide _ (p:=225) rfl (by decide)).proc
      ((runJump (p:=226) (q:=221) rfl (by decide) _).proc r))))

theorem home (z : RAM) (eq : z.c = 2*z.pos) :
    Proc 228 z false {z with pos:=0,c:=0} := by
  induction h : z.pos generalizing z with
  | zero =>
    have c : z.c = 0 := by omega
    have t : {z with pos:=0,c:=0} = z := by cases z; simp_all only
    rw [t]
    exact (zero_pos z (p:=228) rfl (by decide) h).proc
      ((runJump (p:=229) (q:=227) rfl (by decide) _).proc (procRet rfl _))
  | succ n ih =>
    let y := {z with pos:=z.pos-1,c:=z.c-1-1}
    have r := ih y (by simp only [y]; omega) (by simp [y,h])
    have d := dec_pos z (p:=228) rfl (by decide) (by omega)
    have u := retreat {z with pos:=z.pos-1} (p:=230) rfl (by decide) (by dsimp; omega)
    have v := retreat {z with pos:=z.pos-1,c:=z.c-1} (p:=231) rfl (by decide) (by dsimp; omega)
    exact d.proc (u.proc (v.proc ((runJump (p:=232) (q:=228) rfl (by decide) y).proc r)))

def RAMIdle (z : RAM) := z.pos = 0 ∧ z.c = 0
def idle (z : RAM) := {z with pos:=0,c:=0}

theorem atIndex {p : Nat} (op : opAt p = .call 221) (ok : p+1 < 333) (z : RAM) (e : RAMIdle z) :
    Run p z (p+1) {z with a:=0,c:=2*z.a,pos:=z.a} := by
  have r := (seek z).normal op (by decide) ok
  rw [e.1,e.2,Nat.zero_add,Nat.zero_add] at r
  exact r

theorem read (z : RAM) (h : RAMIdle z) :
    Proc 217 z false {z with a:=z.mem (2*z.a)} := by
  let x := {z with a:=0,c:=2*z.a,pos:=z.a}
  let y := {x with a:=x.a+x.cell}
  have k := (home y rfl).normal (p:=219) rfl (by decide) (by decide)
  have out : {y with pos:=0,c:=0} = {z with a:=z.mem (2*z.a)} := by
    simp only [y,x,RAM.cell,Nat.zero_add]
    rw [h.1,h.2]
  rw [out] at k
  exact (atIndex (p:=217) rfl (by decide) z h).proc
    (((add_cell x).normal (p:=218) rfl (by decide) (by decide)).proc (k.proc (procRet rfl _)))

end Ops
#print axioms Ops.seek
#print axioms Ops.home
#print axioms Ops.read

end TreeTape
