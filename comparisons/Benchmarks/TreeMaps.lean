import TreePass
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

def startCounter (z : RAM) (b e : Nat) : RAM := {z with a:=0,w:=e,v:=b}

theorem prepareMap (z : RAM) (h : Ready z) :
    Run 129 z 132 (startCounter z 0 z.m) := by
  refine Run.trans ((add_m _).normal (p:=129) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_w _).normal (p:=130) rfl (by decide) (by decide)) ?_
  simp only [startCounter,h.2,Nat.zero_add]
  exact (put_v _).normal (p:=131) rfl (by decide) (by decide)
theorem prepareTrial (z : RAM) (h : Ready z) :
    Run 147 z 151 (startCounter z z.n z.l) := by
  refine Run.trans ((add_l _).normal (p:=147) rfl (by decide) (by decide)) ?_
  refine Run.trans ((put_w _).normal (p:=148) rfl (by decide) (by decide)) ?_
  refine Run.trans ((add_n _).normal (p:=149) rfl (by decide) (by decide)) ?_
  simp only [startCounter,h.2,Nat.zero_add]
  exact (put_v _).normal (p:=150) rfl (by decide) (by decide)

theorem cycleDigits {p q r : Nat} (op : opAt q = .call 154)
    (ok : q+2 < 333) (j : opAt (q+1) = .jump p) (lo : p < 333)
    {b e : Nat} (z : RAM) (h : Ready z) (le : b ≤ e)
    (prep : Run r z q (startCounter z b e))
    (legal : Fits (cap z.mem) (dig z.mem) b e) :
    ∃ s w g, Run r z (if s then q+2 else p) (bumped (startCounter z b e) w g) ∧
        Change z.mem g b e s := by
  let x := startCounter z b e
  have ready : Ready x := ⟨h.1,rfl⟩
  obtain ⟨w,g,s,pr,ch⟩ := bump x ready le legal
  refine ⟨s,w,g,prep.trans ?_,ch⟩
  cases s
  · exact (pr.normal op (by decide) (by omega)).trans (runJump j lo _)
  · exact pr.skip op (by decide) ok

variable {n i j : Nat} {z : RAM} {d : Mem}
theorem cycleMap (a : Record n i d) (m : Mapped n d i j z) :
    ∃ s y, Run 129 z (if s then 134 else 72) y ∧ Mapped n d i j y ∧ Change z.mem y.mem 0 (dim d i) s := by
  have p := prepareMap z m.ready
  rw [m.len] at p
  obtain ⟨s,w,g,r,t⟩ := cycleDigits (q:=132) (p:=72) rfl (by decide) rfl (by decide)
    z m.ready (Nat.zero_le _) p m.digitsOK.legal
  refine ⟨s,_,r,⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,m.size,m.wide,m.endAt⟩,?_,?_⟩,m.src,m.dst,m.len,?_⟩,t⟩
  · change Same (cap g) _ _ _
    rw [t.capacities];exact m.caps
  · exact fun k l h => (t.outside k (.inr (Nat.le_trans a.size l))).trans (m.digits _ l h)
  · have u := t.transfer m.digitsOK.sizes
    exact ⟨u.2.1,u.1⟩

theorem mapSearch (a : Record n i d) (b : Record n j d) (m : Mapped n d i j z)
    (start : ∀ k, k < dim d i → dig z.mem k = 0) :
    (HasMap n d i j ∧ ∃ y, Run 72 z 147 y ∧ Mapped n d i j y) ∨
    (¬HasMap n d i j ∧ ∃ y, Run 72 z 134 y ∧ Mapped n d i j y) := by
  exact search (c:=fun _ => d j) (b:=0) (e:=dim d i) (P:=Pass n d i j)
    (I:=Mapped n d i j) (fun _ u => u.digitsOK) (fun _ u => tryMap a b u)
    (fun _ u => cycleMap a u) z m (coversAll fun k _ l => start k l)

end Ops
#print axioms Ops.mapSearch

end TreeTape
