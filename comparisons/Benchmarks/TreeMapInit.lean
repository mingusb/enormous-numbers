import TreeMaps
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

def started (z : RAM) := {z with m:=dim (dig z.mem) z.i,h:=dig z.mem z.j,u:=0,a:=0}
theorem openMap (z : RAM) (h : Ready z) : Run 47 z 56 (started z) := by
  refine Run.trans ((add_i _).normal (p:=47) rfl (by decide) (by decide)) ?_
  refine Run.trans ((read _ (by exact h.1)).normal (p:=48) rfl (by decide) (by decide)) ?_
  refine Run.trans (short_m _) ?_
  simp only [h.2,Nat.zero_add]
  refine Run.trans (inc_m _ (p:=51) rfl (by decide)) ?_
  refine Run.trans ((add_j _).normal (p:=52) rfl (by decide) (by decide)) ?_
  refine Run.trans ((read _ (by exact h.1)).normal (p:=53) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_h _).normal (p:=54) rfl (by decide) (by decide)) ?_
  simp only [started,dim,dig,Nat.zero_add]
  exact (put_u _).normal (p:=55) rfl (by decide) (by decide)

def planted (z : RAM) := {z with a:=0,u:=z.u+1,pos:=0,c:=0,k:=0,mem:=enterCell z.mem z.u z.h}
theorem plant (z : RAM) (h : Ready z) :
    Run 56 z 70 {planted z with a:=z.u+1,k:=z.m} := by
  refine Run.trans ((add_u _).normal (p:=56) rfl (by decide) (by decide)) ?_
  refine Run.trans (atIndex (p:=57) rfl (by decide) _ (by exact h.1)) ?_
  refine Run.trans (clear_cell _ (p:=58) rfl rfl rfl (by decide)) ?_
  simp only [RAM.edit,h.2,Nat.zero_add]
  refine Run.trans (slide _ (p:=61) rfl (by decide)) ?_
  refine Run.trans ((add_h _).normal (p:=62) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_cell _).normal (p:=63) rfl (by decide) (by decide)) ?_
  refine Run.trans (retreat _ (p:=64) rfl (by decide) (by simp only [RAM.edit,clearAK,Nat.zero_add]; omega)) ?_
  simp only [RAM.edit,Nat.zero_add,Nat.add_sub_cancel]
  refine Run.trans ((home _ (by rfl)).normal (p:=65) rfl (by decide) (by decide)) ?_
  refine Run.trans (inc_u _ (p:=66) rfl (by decide)) ?_
  refine Run.trans ((add_m _).normal (p:=67) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=68) rfl (by decide) (by decide)) ?_
  refine align ((add_u _).normal (p:=69) rfl (by decide) (by decide)) ?_
  simp only [planted,enterCell,Nat.zero_add]
theorem plantMore (z : RAM) (h : Ready z) (lt : z.u+1 < z.m) : Run 56 z 56 (planted z) := by
  refine Run.trans (plant z h) ?_
  refine Run.trans (testNo (mismatch _) (p:=70) rfl (by decide) (by decide)
    (by exact decide_eq_false (Nat.ne_of_lt lt))) ?_
  exact runJump (p:=71) (q:=56) rfl (by decide) _
theorem plantLast (z : RAM) (h : Ready z) (eq : z.u+1 = z.m) : Run 56 z 72 (planted z) := by
  refine Run.trans (plant z h) ?_
  exact testYes (mismatch _) (p:=70) rfl (by decide) (by decide) (by exact decide_eq_true eq)

variable {n i j : Nat} {d : Mem}
structure Planting (n : Nat) (d : Mem) (i j : Nat) (z : RAM) : Prop extends WithData n d z where
  src : z.i = i
  dst : z.j = j
  len : z.m = dim d i
  radix : z.h = d j
  zero : ∀ t, t<z.u → dig z.mem t=0
  set : ∀ t, t<z.u → cap z.mem t=d j

theorem planting {z : RAM} (s : Planting n d i j z) (l : z.u < n) : Planting n d i j (planted z) := by
  refine ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,s.size,s.wide,s.endAt⟩,?_,?_⟩,s.src,s.dst,s.len,s.radix,?_,?_⟩
  · exact fun t lo hi => (cap_else _ _ _ _ (by omega)).trans (s.caps t lo hi)
  · exact fun t lo hi => (dig_else _ _ _ _ (by omega)).trans (s.digits t lo hi)
  · intro t b
    change t<z.u+1 at b
    by_cases a : t=z.u
    · subst t; exact dig_init _ _ _
    · exact (dig_else _ _ _ _ a).trans (s.zero t (by omega))
  · intro t b
    change t<z.u+1 at b
    by_cases a : t=z.u
    · subst t; exact (cap_init _ _ _).trans s.radix
    · exact (cap_else _ _ _ _ a).trans (s.set t (by omega))

theorem plantAll (a : Record n i d) (z : RAM) (s : Planting n d i j z) (l : z.u < z.m) :
    ∃ y, Run 56 z 72 y ∧ Mapped n d i j y ∧ ∀ t, t < dim d i → dig y.mem t = 0 := by
  have b := a.size
  have len := s.len
  have q := planting s (by omega)
  by_cases eq : z.u+1 = z.m
  · have r : (planted z).u = dim d i := eq.trans len
    have zero := q.zero
    have cap' := q.set
    rw [r] at zero cap'
    refine ⟨_,plantLast z s.ready eq,⟨q.toWithData,q.src,q.dst,q.len,
      ⟨fun t _ h => cap' _ h,fun t _ h => ?_⟩⟩,zero⟩
    rw [zero _ h]; exact Nat.zero_le _
  · have k := plantMore z s.ready (by omega)
    obtain ⟨y,g,v,p⟩ := plantAll a (planted z) q (by change z.u+1 < z.m;omega)
    exact ⟨y,k.trans g,v,p⟩
termination_by z.m-z.u
decreasing_by simp only [planted]; omega

theorem checkPair {z : RAM} (a : Record n i d) (b : Record n j d) (ready : WithData n d z)
    (src : z.i=i) (dst : z.j=j) :
    (HasMap n d i j ∧ ∃ y, Run 47 z 147 y ∧ Mapped n d i j y) ∨
    (¬HasMap n d i j ∧ ∃ y, Run 47 z 134 y ∧ Mapped n d i j y) := by
  have p : Planting n d i j (started z) := by
    refine ⟨⟨⟨⟨ready.ready.1,rfl⟩,ready.size,ready.wide,ready.endAt⟩,ready.caps,ready.digits⟩,
      src,dst,?_,?_,fun t h => False.elim (Nat.not_lt_zero _ h),fun t h => False.elim (Nat.not_lt_zero _ h)⟩
    · simp only [started,dim,src,a.sizeEq ready.digits]
    · simp only [started,dst,b.sizeEq ready.digits]
  obtain ⟨w,g,m,h⟩ := plantAll a (started z) p (Nat.succ_pos _)
  have first := (openMap z ready.ready).trans g
  rcases mapSearch a b m h with ⟨yes,y,t,u⟩|⟨no,y,t,u⟩
  · exact .inl ⟨yes,y,first.trans t,u⟩
  · exact .inr ⟨no,y,first.trans t,u⟩

end Ops
#print axioms Ops.checkPair

end TreeTape
