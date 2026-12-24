import TreeMapInit
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

theorem firstIndex (z : RAM) (h : Ready z) : Run 37 z 39 {z with a:=0,i:=z.n} := by
  refine Run.trans ((add_n _).normal (p:=37) rfl (by decide) (by decide)) ?_
  simp only [h.2,Nat.zero_add]
  exact (put_i _).normal (p:=38) rfl (by decide) (by decide)

theorem secondIndex (z : RAM) (h : Ready z) : Run 39 z 42 {z with a:=0,j:=z.i+z.d} := by
  refine Run.trans ((add_i _).normal (p:=39) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_d _).normal (p:=40) rfl (by decide) (by decide)) ?_
  simp only [h.2,Nat.zero_add]
  exact (put_j _).normal (p:=41) rfl (by decide) (by decide)

def cleanZ (z : RAM) := {z with a:=0,k:=0}
theorem againstLimit (z : RAM) (h : Ready z) : Run 42 z 45 {z with a:=z.j,k:=z.l} := by
  refine Run.trans ((add_l _).normal (p:=42) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=43) rfl (by decide) (by decide)) ?_
  refine align ((add_j _).normal (p:=44) rfl (by decide) (by decide)) ?_
  simp only [h.2,Nat.zero_add]
theorem secondEnd (z : RAM) (h : Ready z) (e : z.j=z.l) : Run 42 z 138 (cleanZ z) := by
  refine Run.trans (againstLimit z h) ?_
  refine Run.trans (testNo (matchPair _) (p:=45) rfl (by decide) (by decide)
    (by exact decide_eq_false (fun a => a e))) ?_
  exact runJump (p:=46) (q:=138) rfl (by decide) _
theorem secondNext (z : RAM) (h : Ready z) (e : z.j≠z.l) : Run 42 z 47 (cleanZ z) := by
  refine Run.trans (againstLimit z h) ?_
  exact testYes (matchPair _) (p:=45) rfl (by decide) (by decide) (by exact decide_eq_true e)

theorem advanceJ (z : RAM) (h : Ready z) : Run 134 z 42 {z with a:=0,j:=z.j+z.d} := by
  refine Run.trans ((add_j _).normal (p:=134) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_d _).normal (p:=135) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_j _).normal (p:=136) rfl (by decide) (by decide)) ?_
  simp only [h.2,Nat.zero_add]
  exact runJump (p:=137) (q:=42) rfl (by decide) _
def nextI (z : RAM) := {z with a:=0,k:=0,i:=z.i+z.d}
theorem advanceI (z : RAM) (h : Ready z) : Run 138 z 144 {nextI z with a:=z.i+z.d,k:=z.l} := by
  refine Run.trans ((add_i _).normal (p:=138) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_d _).normal (p:=139) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_i _).normal (p:=140) rfl (by decide) (by decide)) ?_
  simp only [h.2,Nat.zero_add]
  refine Run.trans ((add_l _).normal (p:=141) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_k _).normal (p:=142) rfl (by decide) (by decide)) ?_
  refine align ((add_i _).normal (p:=143) rfl (by decide) (by decide)) ?_
  simp only [nextI,Nat.zero_add]
theorem firstEnd (z : RAM) (h : Ready z) (e : z.i+z.d=z.l) : Run 138 z 0 (nextI z) := by
  refine Run.trans (advanceI z h) ?_
  refine Run.trans (testNo (matchPair _) (p:=144) rfl (by decide) (by decide)
    (by exact decide_eq_false (fun a => a e))) ?_
  exact runJump (p:=145) (q:=0) rfl (by decide) _
theorem firstNext (z : RAM) (h : Ready z) (e : z.i+z.d≠z.l) : Run 138 z 39 (nextI z) := by
  refine Run.trans (advanceI z h) ?_
  refine Run.trans (testYes (matchPair _) (p:=144) rfl (by decide) (by decide)
    (by exact decide_eq_true e)) ?_
  exact runJump (p:=146) (q:=39) rfl (by decide) _

variable {n : Nat} {d : Mem}
def ClearJ (n : Nat) (d : Mem) (i j : Nat) :=
  ∀ k, j≤k → k<n → ¬HasMap n d (loc n i) (loc n k)
def ClearI (n : Nat) (d : Mem) (i : Nat) :=
  ∀ k, i≤k → k<n → ClearJ n d k (k+1)
theorem pairsJ (a : Legal n d) (i j : Nat) (lt : i<j) (hi : j≤n) (z : RAM)
    (w : WithData n d z) (s : z.i=loc n i) (q : z.j=loc n j) :
    (ClearJ n d i j ∧ ∃ y, Run 42 z 138 y ∧ WithData n d y ∧ y.i=loc n i) ∨
    (¬ClearJ n d i j ∧ ∃ y, Run 42 z 147 y ∧ WithData n d y) := by
  have wc : WithData n d (cleanZ z) :=
    ⟨⟨⟨w.ready.1,rfl⟩,w.size,w.wide,w.endAt⟩,w.caps,w.digits⟩
  by_cases e : j=n
  · subst j
    exact .inl ⟨fun k l h => by omega,_,secondEnd z w.ready (q.trans w.endAt.symm),wc,s⟩
  have jn : j<n := by omega
  have stop := loc_lt n jn
  have st := secondNext z w.ready (by rw [q,w.endAt];exact Nat.ne_of_lt stop)
  rcases checkPair (a.record (i:=i) (by omega)) (a.record jn) wc s q with
    ⟨bad,y,g,b⟩|⟨good,y,g,b⟩
  · exact .inr ⟨fun all => all j (Nat.le_refl _) jn bad,y,st.trans g,b.toWithData⟩
  let x := {y with a:=0,j:=y.j+y.d}
  have f : WithData n d x := ⟨⟨⟨b.ready.1,rfl⟩,b.size,b.wide,b.endAt⟩,b.caps,b.digits⟩
  have addr : x.j = loc n (j+1) := by simp only [x,b.dst,b.wide,loc_s]
  have part := st.trans (g.trans (advanceJ y b.ready))
  rcases pairsJ a i (j+1) (by omega) jn x f b.src addr with ⟨all,u,r,t,v⟩|⟨no,u,r,t⟩
  · refine .inl ⟨?_,u,part.trans r,t,v⟩
    intro k l h
    by_cases p : k=j
    · subst k; exact good
    · exact all k (by omega) h
  · exact .inr ⟨fun all => no (fun k l h => all k (by omega) h),u,part.trans r,t⟩
termination_by n-j
decreasing_by omega

theorem pairsI (a : Legal n d) (i : Nat) (hi : i<n) (z : RAM)
    (w : WithData n d z) (s : z.i=loc n i) :
    (ClearI n d i ∧ ∃ y, Run 39 z 0 y ∧ WithData n d y) ∨
    (¬ClearI n d i ∧ ∃ y, Run 39 z 147 y ∧ WithData n d y) := by
  let x := {z with a:=0,j:=z.i+z.d}
  have f : WithData n d x := ⟨⟨⟨w.ready.1,rfl⟩,w.size,w.wide,w.endAt⟩,w.caps,w.digits⟩
  have st := secondIndex z w.ready
  have q : x.j = loc n (i+1) := by simp only [x,w.wide,s,loc_s]
  rcases pairsJ a i (i+1) (by omega) hi x f s q with ⟨yes,y,g,b,t⟩|⟨bad,y,g,b⟩
  case inr => exact .inr ⟨fun all => bad (all _ (Nat.le_refl _) hi),y,st.trans g,b⟩
  have e : (nextI y).i = loc n (i+1) := by simp only [nextI,t,b.wide,loc_s]
  have u : WithData n d (nextI y) := ⟨⟨⟨b.ready.1,rfl⟩,b.size,b.wide,b.endAt⟩,b.caps,b.digits⟩
  have v : y.i+y.d=loc n (i+1) := e
  by_cases endi : i+1=n
  · have finish := firstEnd y b.ready (by rw [v,endi,b.endAt];rfl)
    refine .inl ⟨?_,_,st.trans (g.trans finish),u⟩
    intro k l h
    have : k=i := by omega
    subst k;exact yes
  have more := firstNext y b.ready (by rw [v,b.endAt]; exact Nat.ne_of_lt (loc_lt n (by omega : i+1<n)))
  have part := st.trans (g.trans more)
  rcases pairsI a (i+1) (by omega) (nextI y) u e with ⟨all,w',r,p⟩|⟨no,w',r,p⟩
  · refine .inl ⟨?_,w',part.trans r,p⟩
    intro k l h
    by_cases last : k=i
    · subst k;exact yes
    · exact all k (by omega) h
  · exact .inr ⟨fun all => no (fun k l h => all k (by omega) h),w',part.trans r,p⟩
termination_by n-i
decreasing_by omega

theorem checkAll (a : Legal n d) (p : 0<n) (z : RAM) (w : WithData n d z) :
    (Avoids n d ∧ ∃ y, Run 37 z 0 y ∧ WithData n d y) ∨
    (¬Avoids n d ∧ ∃ y, Run 37 z 147 y ∧ WithData n d y) := by
  let x := {z with a:=0,i:=z.n}
  have f : WithData n d x := ⟨⟨⟨w.ready.1,rfl⟩,w.size,w.wide,w.endAt⟩,w.caps,w.digits⟩
  have st := firstIndex z w.ready
  rcases pairsI a 0 p x f (by simp [x,loc,w.size]) with ⟨yes,y,g,b⟩|⟨no,y,g,b⟩
  · exact .inl ⟨fun i j l h => yes i (Nat.zero_le _) (by omega) j l h,y,st.trans g,b⟩
  · exact .inr ⟨fun all => no (fun i _ _ j l h => all i j l h),y,st.trans g,b⟩

end Ops
#print axioms Ops.checkAll

end TreeTape
