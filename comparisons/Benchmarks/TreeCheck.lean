import TreeTests2
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

structure Steady (z y : RAM) : Prop where
  ready : Ready y
  n : y.n=z.n
  d : y.d=z.d
  l : y.l=z.l
  i : y.i=z.i
  j : y.j=z.j
  m : y.m=z.m
  mem : y.mem=z.mem
theorem Steady.trans {z y t : RAM} (a : Steady z y) (b : Steady y t) : Steady z t :=
  ⟨b.ready,b.n.trans a.n,b.d.trans a.d,b.l.trans a.l,b.i.trans a.i,b.j.trans a.j,
    b.m.trans a.m,b.mem.trans a.mem⟩

structure DataOK (z : RAM) : Prop where
  a : parentOK (par z.mem z.n z.i) z.n
  b : parentOK (par z.mem z.n z.j) z.n
  source : z.m ≤ z.n
  target : ∀ u, u<z.m → dig z.mem u < z.n
theorem DataOK.keep {z y : RAM} (a : DataOK z) (k : Steady z y) : DataOK y := by
  constructor <;> simp only [k.n,k.i,k.j,k.m,k.mem]
  · exact a.a
  · exact a.b
  · exact a.source
  · exact a.target

def vertex (z : RAM) (u : Nat) : Prop :=
  ColorAt (dig z.mem) z.i z.j (dig z.mem) u ∧ ∀ v, v < u → MeetAt z.n (dig z.mem) z.i z.j (dig z.mem) u v
def everyV (z : RAM) := ∀ v, v < z.v → MeetAt z.n (dig z.mem) z.i z.j (dig z.mem) z.u v
def everyU (z : RAM) := ∀ u, u < z.u → vertex z u

theorem pairCase (z : RAM) (h : Ready z) (ok : DataOK z) (a : z.u < z.m)
    (b : z.v < z.u) (e : z.fu = dig z.mem z.u) :
    let P := MeetAt z.n (dig z.mem) z.i z.j (dig z.mem) z.u z.v
    (P ∧ Run 97 z 95 (finalPair z)) ∨
    (¬ P ∧ ∃ y, Run 97 z 129 y ∧ Steady z y) := by
  dsimp only [MeetAt]
  rw [← e]
  by_cases ne : dig z.mem z.v = z.fu
  · exact .inr ⟨fun h => h.1 ne,_,clash z h ne,⟨⟨h.1,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  have ua := Nat.lt_of_lt_of_le a ok.source
  have va := Nat.lt_trans b ua
  have first := firstMeet z h ok.a ua va
  have second := secondMeet z h ok.b (e.symm ▸ ok.target z.u a) (ok.target _ (Nat.lt_trans b a))
  have main := (firstPair z h ne).trans (first.trans second)
  by_cases pos : imageS z = joinT z
  · exact .inl ⟨⟨ne,pos⟩,main.trans (agrees z pos)⟩
  · exact .inr ⟨fun t => pos t.2,_,main.trans (fails z pos),
      ⟨⟨h.1,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem loopV (z : RAM) (h : Ready z) (ok : DataOK z) (a : z.u < z.m)
    (b : z.v ≤ z.u) (e : z.fu = dig z.mem z.u) :
    (everyV z ∧ ∃ y, Run 95 z 74 y ∧ Steady z y ∧ y.u=z.u) ∨
    (¬ everyV z ∧ ∃ y, Run 95 z 129 y ∧ Steady z y) := by
  by_cases zero : z.v=0
  · exact .inl ⟨fun v l => by omega,z,(zero_v z (p:=95) rfl (by decide) zero).trans
      (runJump (p:=96) (q:=74) rfl (by decide) _),⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  let x := {z with v:=z.v-1}
  have j : Run 95 z 97 x := dec_v z rfl (by decide) (by omega)
  have sx : Steady z x := ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rcases pairCase x h (ok.keep sx) a (by change z.v-1 < z.u;omega) e with ⟨pass,r⟩|⟨bad,y,r,t⟩
  · have sy : Steady z (finalPair x) := ⟨⟨h.1,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have g := j.trans r
    rcases loopV (finalPair x) sy.ready (ok.keep sy) a (by change z.v-1 ≤ z.u; omega) e with
        ⟨yes,y,m,t,u⟩|⟨no,y,m,t⟩
    · refine .inl ⟨?_,y,g.trans m,sy.trans t,u⟩
      intro v l
      by_cases endv : v=z.v-1
      · subst v; exact pass
      · exact yes v (by change v<z.v-1;omega)
    · exact .inr ⟨fun all => no (fun v l => all v (by change v<z.v-1 at l;omega)),y,g.trans m,sy.trans t⟩
  · exact .inr ⟨fun all => bad (all _ (by change z.v-1 < z.v;omega)),y,j.trans r,sx.trans t⟩
termination_by z.v
decreasing_by change z.v-1<z.v;omega

theorem inspectU (z : RAM) (h : Ready z) (ok : DataOK z) (a : z.u < z.m) :
    (vertex z z.u ∧ ∃ y, Run 76 z 74 y ∧ Steady z y ∧ y.u=z.u) ∨
    (¬vertex z z.u ∧ ∃ y, Run 76 z 129 y ∧ Steady z y) := by
  by_cases col : ColorAt (dig z.mem) z.i z.j (dig z.mem) z.u
  · let w := {byColor z with v:=z.u}
    have t : Steady z w := ⟨⟨h.1,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have g := sameColor z h col
    rcases loopV w t.ready (ok.keep t) a (Nat.le_refl _) rfl with ⟨yes,y,m,s,v⟩|⟨no,y,m,s⟩
    · exact .inl ⟨⟨col,yes⟩,y,g.trans m,t.trans s,v⟩
    · exact .inr ⟨fun all => no all.2,y,g.trans m,t.trans s⟩
  · exact .inr ⟨fun all => col all.1,_,mismatchColor z h col,⟨⟨h.1,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem loopU (z : RAM) (h : Ready z) (ok : DataOK z) (a : z.u ≤ z.m) :
    (everyU z ∧ ∃ y, Run 74 z 147 y ∧ Steady z y) ∨
    (¬everyU z ∧ ∃ y, Run 74 z 129 y ∧ Steady z y) := by
  by_cases zero : z.u=0
  · exact .inl ⟨fun v l => by omega,z,(zero_u z (p:=74) rfl (by decide) zero).trans
      (runJump (p:=75) (q:=147) rfl (by decide) _),⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  let x := {z with u:=z.u-1}
  have sx : Steady z x := ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have j : Run 74 z 76 x := dec_u z rfl (by decide) (by omega)
  rcases inspectU x h (ok.keep sx) (by change z.u-1 < z.m; omega) with
      ⟨pass,y,r,t,v⟩|⟨bad,y,r,t⟩
  · have sy := sx.trans t
    have e : y.u=z.u-1 := v
    have g := j.trans r
    rcases loopU y sy.ready (ok.keep sy) (by rw [e,sy.m];omega) with ⟨yes,w,m,l⟩|⟨no,w,m,l⟩
    · refine .inl ⟨?_,w,g.trans m,sy.trans l⟩
      intro u k
      by_cases last : u=z.u-1
      · subst u; exact pass
      · have r' := yes u (by omega)
        simp only [vertex,sy.n,sy.i,sy.j,sy.mem] at r'
        exact r'
    · refine .inr ⟨?_,w,g.trans m,sy.trans l⟩
      intro all
      apply no
      intro u k
      simp only [vertex,sy.n,sy.i,sy.j,sy.mem]
      exact all u (by omega)
  · exact .inr ⟨fun all => bad (all _ (by change z.u-1 < z.u;omega)),y,j.trans r,sx.trans t⟩
termination_by z.u
decreasing_by omega

end Ops
#print axioms Ops.pairCase
#print axioms Ops.loopV
#print axioms Ops.loopU

end TreeTape
