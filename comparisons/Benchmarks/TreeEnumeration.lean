import TreeSweep
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

structure Counter (c : Mem) (b e : Nat) (z : RAM) : Prop where
  sizes : Same (cap z.mem) c b e
  valid : Fits c (dig z.mem) b e

theorem Counter.legal {c : Mem} {b e : Nat} {z : RAM} (ok : Counter c b e z) :
    Fits (cap z.mem) (dig z.mem) b e := by
  intro i lo hi
  rw [ok.sizes _ lo hi]
  exact ok.valid _ lo hi

theorem Change.after {f g c : Mem} {b e : Nat} {s : Bool} {z : RAM}
    (eq : f = z.mem) (ch : Change f g b e s) (t : Counter c b e z) :
    Counter c b e {z with mem:=g} := by
  subst f
  obtain ⟨v,c',_⟩ := ch.transfer t.sizes
  exact ⟨c',v⟩

def Found (c : Mem) (b e : Nat) (P : Mem → Prop) := ∃ d, Fits c d b e ∧ P d

-- If the current word fails, every successful word in the remaining
-- interval still fits after one advance. A rollover has no successor.
theorem search {p yes no reject : Nat} {c : Mem} {b e : Nat}
    {P : Mem → Prop} {I : RAM → Prop}
    (valid : ∀ z, I z → Counter c b e z)
    (tryOne : ∀ z, I z →
      (P (dig z.mem) ∧ ∃ y, Run p z yes y ∧ I y) ∨
      ((∀ d, Fits c d b e → Same (dig z.mem) d b e → ¬P d) ∧
        ∃ y, Run p z reject y ∧ I y ∧ Same (dig y.mem) (dig z.mem) b e))
    (next : ∀ z, I z → ∃ s y, Run reject z (if s then no else p) y ∧ I y ∧
        Change z.mem y.mem b e s)
    (z : RAM) (ok : I z)
    (covers : Found c b e P → ∃ d, Fits c d b e ∧ P d ∧ room c d b e ≤ room c (dig z.mem) b e) :
    (Found c b e P ∧ ∃ y, Run p z yes y ∧ I y) ∨
    (¬Found c b e P ∧ ∃ y, Run p z no y ∧ I y) := by
  have t := valid z ok
  rcases tryOne z ok with ⟨good,r⟩|⟨bad,y,g,v,k⟩
  · exact .inl ⟨⟨_,t.valid,good⟩,r⟩
  obtain ⟨s,u,j,vu,ch⟩ := next y v
  have pr := (ch.transfer (valid y v).sizes).2.2
  have same : Same c c b e := fun _ _ _ => rfl
  rw [sameRoom same k] at pr
  have lower (w : Found c b e P) :
      ∃ d, Fits c d b e ∧ P d ∧ room c d b e < room c (dig z.mem) b e := by
    obtain ⟨d,l,h,a⟩ := covers w
    exact ⟨d,l,h,Nat.lt_of_le_of_ne a (fun eq => bad d l (uniqueRoom t.valid l eq.symm) h)⟩
  cases s
  · change room c (dig z.mem) b e = room c (dig u.mem) b e + 1 at pr
    have cover' (w : Found c b e P) :
        ∃ d, Fits c d b e ∧ P d ∧ room c d b e ≤ room c (dig u.mem) b e := by
      obtain ⟨d,l,h,a⟩ := lower w
      exact ⟨d,l,h,by omega⟩
    have r : Run p z p u := g.trans j
    rcases search valid tryOne next u vu cover' with ⟨w,a,j,k⟩|⟨w,a,j,k⟩
    · exact .inl ⟨w,a,r.trans j,k⟩
    · exact .inr ⟨w,a,r.trans j,k⟩
  · change room c (dig z.mem) b e = 0 at pr
    refine .inr ⟨?_,u,g.trans j,vu⟩
    intro w
    obtain ⟨_,_,_,a⟩ := lower w
    omega
termination_by room c (dig z.mem) b e
decreasing_by omega

theorem coversAll {c : Mem} {b e : Nat} {P : Mem → Prop} {z : RAM}
    (start : ∀ i, b ≤ i → i < e → dig z.mem i = 0) (w : Found c b e P) :
    ∃ d, Fits c d b e ∧ P d ∧ room c d b e ≤ room c (dig z.mem) b e := by
  obtain ⟨d,v,q⟩ := w
  exact ⟨d,v,q,roomMax _ _ _ start⟩

end Ops
#print axioms Ops.search

end TreeTape
