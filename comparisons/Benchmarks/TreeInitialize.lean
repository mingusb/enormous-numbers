import TreeFillOps
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

structure Prefix (n e : Nat) (f : Mem) : Prop where
  sizes : Same (cap f) (layout n) n e
  zero : ∀ j, n ≤ j → j < e → dig f j = 0

structure Fresh (n : Nat) (z : RAM) : Prop where
  ready : Ready z
  size : z.n=n
  wide : z.d=width n
  init : Prefix n z.l z.mem

variable {n i e : Nat} {f : Mem} {z : RAM}

theorem Prefix.extend (a : Prefix n e f) {v : Nat} (val : layout n e = v) :
    Prefix n (e+1) (enterCell f e v) := by
  constructor
  · intro k lo hi
    by_cases q : k=e
    · subst k;exact (cap_init _ _ _).trans val.symm
    exact (cap_else _ _ _ _ q).trans (a.sizes _ lo (by omega))
  · intro k lo hi
    by_cases q : k=e
    · subst k;exact dig_init _ _ _
    exact (dig_else _ _ _ _ q).trans (a.zero _ lo (by omega))

theorem freshColors (z : RAM) (a : Fresh n z) (idx : z.i=i) (l : z.u≤n)
    (addr : z.l = loc n i + (n-z.u) + 1) :
    ∃ y, Run 14 z 21 y ∧ Fresh n y ∧ y.i=i ∧ y.u=0 ∧ y.l=loc n i+n+1 := by
  by_cases done : z.u=0
  · refine ⟨_,colorsDone z a.ready done,⟨⟨a.ready.1,rfl⟩,a.size,a.wide,a.init⟩,idx,rfl,?_⟩
    simp only [addr,done,Nat.sub_zero]
  let y := {(fill z 2) with u:=z.u-1}
  have atCap : layout n z.l = 2 := by
    rw [addr]; exact layoutColor (n:=n) (i:=i) (u:=n-z.u) (by omega)
  have b : Fresh n y := ⟨⟨a.ready.1,rfl⟩,a.size,a.wide,a.init.extend atCap⟩
  have start : y.l = loc n i + (n-y.u)+1 := by simp only [y,fill]; omega
  obtain ⟨w,g,v,c,p,t⟩ := freshColors y b idx (by simp only [y];omega) start
  exact ⟨w,(makeColor z a.ready (by omega)).trans g,v,c,p,t⟩
termination_by z.u
decreasing_by omega

theorem freshParents (z : RAM) (a : Fresh n z) (idx : z.i=i) (l : z.u<n)
    (addr : z.l = loc n i+n+z.u+1) :
    ∃ y, Run 21 z 31 y ∧ Fresh n y ∧ y.i=i ∧ y.l=loc n (i+1) := by
  have atCap : layout n z.l = z.u-1 := by rw [addr];exact layoutParent (i:=i) l
  have b : Fresh n (nextParent z) := ⟨⟨a.ready.1,rfl⟩,a.size,a.wide,a.init.extend atCap⟩
  have e := a.size
  by_cases done : z.u+1=n
  · refine ⟨_,lastParent z a.ready (by omega),b,idx,?_⟩
    simp only [nextParent,fill,loc_s,width];omega
  have start : (nextParent z).l = loc n i+n+(nextParent z).u+1 := by
    simp only [nextParent,fill];omega
  obtain ⟨w,g,v,c,p⟩ := freshParents (nextParent z) b idx (by simp only [nextParent];omega) start
  exact ⟨w,(anotherParent z a.ready (by omega)).trans g,v,c,p⟩
termination_by n-z.u
decreasing_by simp only [nextParent];omega

theorem buildArray (z : RAM) (a : Fresh n z) (hi : z.i<n) (addr : z.l=loc n z.i) :
    ∃ t, Run 10 z 37 t ∧ Candidate n t ∧ ∀ j, n≤j → j<limit n → dig t.mem j=0 := by
  let y := {(fill z z.i) with u:=z.n}
  have atCap : layout n z.l = z.i := by rw [addr,layoutSize]
  have b : Fresh n y := ⟨⟨a.ready.1,rfl⟩,a.size,a.wide,a.init.extend atCap⟩
  have e := a.size
  obtain ⟨w,g,v,c,p,t⟩ := freshColors (i:=z.i) y b rfl (Nat.le_of_eq e)
    (by simp only [y,fill,e,addr,Nat.sub_self,Nat.add_zero])
  obtain ⟨x,r,q,j,k⟩ := freshParents w v c (by omega) (by rw [p,Nat.add_zero,t])
  have steps := (makeSize z a.ready).trans (g.trans r)
  have xn := q.size
  have f : Fresh n (nextTree x) := ⟨⟨q.ready.1,rfl⟩,xn,q.wide,q.init⟩
  by_cases done : z.i+1=n
  · rw [done] at k
    have u := q.init
    rw [k] at u
    refine ⟨_,steps.trans (lastTree x q.ready (by omega)),
      ⟨⟨f.ready,xn,q.wide,k⟩,⟨u.sizes,?_⟩⟩,u.zero⟩
    intro m l h
    change dig x.mem m ≤ layout n m
    rw [u.zero _ l h]
    exact Nat.zero_le _
  have sub := anotherTree x q.ready (by omega)
  have upd : (nextTree x).i=z.i+1 := by simp [nextTree,j]
  obtain ⟨s,m,a',h⟩ := buildArray _ f (by omega) (by rw [upd];exact k)
  exact ⟨s,steps.trans (sub.trans m),a',h⟩
termination_by n-z.i
decreasing_by omega

theorem setupStage (z : RAM) (r : Ready z) :
    ∃ t, Run 0 z 37 t ∧ Candidate (z.n+1) t ∧ ∀ j, z.n+1≤j → j<limit (z.n+1) → dig t.mem j=0 := by
  have init : Prefix (z.n+1) (z.n+1) z.mem := ⟨fun _ a b => by omega,fun _ a b => by omega⟩
  have s : Fresh (z.n+1) (beginStage z) := ⟨⟨r.1,rfl⟩,rfl,rfl,init⟩
  obtain ⟨t,g,c,h⟩ := buildArray (beginStage z) s (Nat.succ_pos _) (by simp [beginStage,loc])
  exact ⟨t,(bootStage z r).trans g,c,h⟩

theorem completeStage (z : RAM) (h : Ready z) :
    (Successful (z.n+1) ∧ ∃ y, Run 0 z 0 y ∧ Candidate (z.n+1) y) ∨
    (¬Successful (z.n+1) ∧ ∃ y, Run 0 z 153 y ∧ Candidate (z.n+1) y) := by
  obtain ⟨t,g,a,b⟩ := setupStage z h
  rcases trial (z.n+1) (Nat.succ_pos _) t a b with ⟨yes,y,r,u⟩|⟨no,y,r,u⟩
  · exact .inl ⟨yes,y,g.trans r,u⟩
  · exact .inr ⟨no,y,g.trans r,u⟩

end Ops
#print axioms Ops.completeStage

end TreeTape
