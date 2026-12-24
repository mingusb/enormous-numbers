import TreeWrite
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 8000

namespace Ops
set_option pp.maxSteps 80
set_option maxRecDepth 500
set_option linter.unusedSimpArgs false
set_option pp.proofs false

def Ready (z : RAM) := RAMIdle z ∧ z.a=0

def par (f : Mem) (n base x : Nat) := dig f (base+n+x+1)
def parentOK (p : Mem) (m : Nat) := ∀ x, 0 < x → x < m → p x < x
def up (p : Mem) (x : Nat) : Nat := min (p x) (x-1)
theorem up_lt (p : Mem) {x : Nat} (hx : 0 < x) : up p x < x := by unfold up; omega
def joint (p : Mem) (x y : Nat) : Nat :=
  if _h : x = y then x else
  if _k : x > y then joint p (up p x) y else joint p x (up p y)
termination_by x+y
decreasing_by
  · have := up_lt p (x:=x) (by omega); omega
  · have := up_lt p (x:=y) (by omega); omega

theorem joint_eq (p : Mem) (x : Nat) : joint p x x = x := by rw [joint,dite_eq_left rfl]
theorem joint_l {p : Mem} {x y m : Nat} (valid : parentOK p m) (hx : x<m) (gt : x>y) :
    joint p x y = joint p (p x) y := by
  have u : up p x = p x := by have := valid x (by omega) hx; unfold up; omega
  rw [joint,dite_eq_right (by omega),dite_eq_left gt,u]
theorem joint_r {p : Mem} {x y m : Nat} (valid : parentOK p m) (hy : y<m) (lt : x<y) :
    joint p x y = joint p x (p y) := by
  have u : up p y = p y := by have := valid y (by omega) hy; unfold up; omega
  rw [joint,dite_eq_right (by omega),dite_eq_right (by omega),u]

theorem met (z : RAM) (h : Ready z) (e : z.x = z.y) :
    Proc 179 z false {z with k:=0} := by
  refine Run.proc ((add_y _).normal (p:=179) rfl (by decide) (by decide)) ?_
  try dsimp only [clearAK,RAM.edit]
  refine Run.proc ((put_k _).normal (p:=180) rfl (by decide) (by decide)) ?_
  try dsimp only [clearAK,RAM.edit]
  refine Run.proc ((add_x _).normal (p:=181) rfl (by decide) (by decide)) ?_
  try dsimp only [clearAK,RAM.edit]
  refine Run.proc (testNo (matchPair _) (p:=182) rfl (by decide) (by decide) (by simp only [h.2,Nat.zero_add];exact decide_eq_false (by omega))) ?_
  try dsimp only [clearAK,RAM.edit]
  refine Run.proc (runJump (q:=203) (p:=183) rfl (by decide) _) ?_
  simp only [RAM.edit,RAM.cell,clearAK,Nat.zero_add,Nat.add_zero,Nat.add_sub_cancel,h.2,h.1.1,h.1.2,dig,cap,enterCell,Nat.sub_zero]
  exact procRet rfl _


theorem checkNe (z : RAM) (h : Ready z) (e : z.x ≠ z.y) :
    Run 179 z 184 {z with k:=0} := by
  refine Run.trans ((add_y _).normal (p:=179) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=180) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_x _).normal (p:=181) rfl (by decide) (by decide)) ?_
  simp only [h.2,Nat.zero_add]
  exact testYes (matchPair _) (p:=182) rfl (by decide) (by decide) (decide_eq_true e)

theorem testX (z : RAM) (h : Ready z) (e : z.x > z.y) :
    Run 179 z 189 {z with k:=0} := by
  refine Run.trans (checkNe z h (by omega)) ?_
  refine Run.trans ((add_y _).normal (p:=184) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=185) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_x _).normal (p:=186) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add,h.2]
  exact testYes (cmp _) (p:=187) rfl (by decide) (by decide) (decide_eq_true e)

theorem stepX (z : RAM) (h : Ready z) (e : z.x > z.y) :
    Run 179 z 179 {z with a:=0,k:=0,x:=par z.mem z.n z.h z.x} := by
  refine Run.trans (testX z h e) ?_
  refine Run.trans ((add_h _).normal (p:=189) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_n _).normal (p:=190) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_x _).normal (p:=191) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add,h.2]
  refine Run.trans (inc_a _ (p:=192) rfl (by decide)) ?_
  refine Run.trans ((read _ (by exact h.1)).normal (p:=193) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_x _).normal (p:=194) rfl (by decide) (by decide)) ?_
  exact runJump (p:=195) (q:=179) rfl (by decide) _

theorem testY (z : RAM) (h : Ready z) (e : z.x < z.y) :
    Run 179 z 196 {z with k:=0} := by
  refine Run.trans (checkNe z h (by omega)) ?_
  refine Run.trans ((add_y _).normal (p:=184) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=185) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_x _).normal (p:=186) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add,h.2]
  refine Run.trans (testNo (cmp _) (p:=187) rfl (by decide) (by decide) (decide_eq_false (by dsimp;omega))) ?_
  exact runJump (p:=188) (q:=196) rfl (by decide) _

theorem stepY (z : RAM) (h : Ready z) (e : z.x < z.y) :
    Run 179 z 179 {z with a:=0,k:=0,y:=par z.mem z.n z.h z.y} := by
  refine Run.trans (testY z h e) ?_
  refine Run.trans ((add_h _).normal (p:=196) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_n _).normal (p:=197) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_y _).normal (p:=198) rfl (by decide) (by decide)) ?_
  simp only [Nat.zero_add,h.2]
  refine Run.trans (inc_a _ (p:=199) rfl (by decide)) ?_
  refine Run.trans ((read _ (by exact h.1)).normal (p:=200) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_y _).normal (p:=201) rfl (by decide) (by decide)) ?_
  exact runJump (p:=202) (q:=179) rfl (by decide) _


def metState (z : RAM) (x : Nat) := {z with a:=0,k:=0,x:=x,y:=x}
theorem meet (z : RAM) (h : Ready z) (m : Nat) (val : parentOK (par z.mem z.n z.h) m)
    (lx : z.x < m) (ly : z.y < m) :
    Proc 179 z false (metState z (joint (par z.mem z.n z.h) z.x z.y)) := by
  rcases Nat.lt_trichotomy z.x z.y with lt|eq|gt
  · let y := {z with a:=0,k:=0,y:=par z.mem z.n z.h z.y}
    have a := val z.y (by omega) ly
    rw [joint_r val ly lt]
    exact (stepY z h lt).proc (meet y ⟨h.1,rfl⟩ m val lx (Nat.lt_trans a ly))
  · have g := met z h eq
    rw [eq,joint_eq]
    have : metState z z.y = {z with k:=0} := by
      unfold metState; cases z; simp_all only [Ready]
    rw [this]; exact g
  · let y := {z with a:=0,k:=0,x:=par z.mem z.n z.h z.x}
    have a := val z.x (by omega) lx
    rw [joint_l val lx gt]
    exact (stepX z h gt).proc (meet y ⟨h.1,rfl⟩ m val (Nat.lt_trans a lx) ly)
termination_by z.x+z.y
decreasing_by all_goals omega


end Ops
#print axioms Ops.meet

end TreeTape
