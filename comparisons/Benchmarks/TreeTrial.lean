import TreePairs
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

variable {n i j : Nat} {d c g : Mem}

theorem HasMap.transfer (a : Record n i d) (b : Record n j d)
    (eq : Same g d n (limit n)) (m : HasMap n d i j) : HasMap n g i j := by
  obtain ⟨f,ok,h⟩ := m
  have gs : dim g i = dim d i := congrArg Nat.succ (a.sizeEq eq)
  have tg (u : Nat) (hu : u<dim d i) : f u<n :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (ok _ (Nat.zero_le _) hu)) b.size
  refine ⟨f,?_,?_⟩
  · rw [b.sizeEq eq,gs];exact ok
  intro u hu
  rw [gs] at hu
  have p := h u hu
  have pu := Nat.lt_of_lt_of_le hu a.size
  constructor
  · unfold ColorAt
    rw [a.colorEq eq pu,b.colorEq eq (tg _ hu)]
    exact p.1
  · intro v hv
    unfold MeetAt
    rw [a.jointEq eq pu (Nat.lt_trans hv pu),
        b.jointEq eq (tg _ hu) (tg _ (Nat.lt_trans hv hu))]
    exact p.2 _ hv

theorem Avoids.transfer (a : Legal n d) (b : Legal n g)
    (eq : Same g d n (limit n)) (h : Avoids n d) : Avoids n g := by
  intro i j l hi t
  exact h i j l hi (t.transfer (b.record (by omega)) (b.record hi) (fun _ u v => (eq _ u v).symm))

def Successful (n : Nat) := Found (layout n) n (limit n) (Avoids n)
structure Candidate (n : Nat) (z : RAM) : Prop extends Stage n z where
  counter : Counter (layout n) n (limit n) z
theorem WithData.candidate {z : RAM} (v : WithData n d z) (f : Fits (layout n) d n (limit n)) :
    Candidate n z := by
  refine ⟨v.toStage,⟨v.caps,?_⟩⟩
  intro k lo hi
  rw [v.digits _ lo hi];exact f _ lo hi

theorem tryCandidate (n : Nat) (pos : 0<n) (z : RAM) (w : Candidate n z) :
    (Avoids n (dig z.mem) ∧ ∃ y, Run 37 z 0 y ∧ Candidate n y) ∨
    ((∀ d, Fits (layout n) d n (limit n) → Same (dig z.mem) d n (limit n) → ¬Avoids n d) ∧
      ∃ y, Run 37 z 147 y ∧ Candidate n y ∧ Same (dig y.mem) (dig z.mem) n (limit n)) := by
  have a := permitted (format n) w.counter.valid
  have v : WithData n (dig z.mem) z := ⟨w.toStage,w.counter.sizes,fun _ _ _ => rfl⟩
  rcases checkAll a pos z v with ⟨yes,y,g,s⟩ | ⟨no,y,g,s⟩
  · exact .inl ⟨yes,y,g,s.candidate w.counter.valid⟩
  · exact .inr ⟨fun d f e t => no (t.transfer (permitted (format n) f) a e),
                y,g,s.candidate w.counter.valid,s.digits⟩

theorem cycleCandidate (n : Nat) (z : RAM) (w : Candidate n z) :
    ∃ s y, Run 147 z (if s then 153 else 37) y ∧ Candidate n y ∧ Change z.mem y.mem n (limit n) s := by
  have prep := prepareTrial z w.ready
  rw [w.size,w.endAt] at prep
  obtain ⟨s,t,g,r,u⟩ := cycleDigits (q:=151) (p:=37) rfl (by decide) rfl (by decide)
    z w.ready (loc_first n n) prep w.counter.legal
  have b := u.transfer w.counter.sizes
  exact ⟨s,_,r,⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,w.size,w.wide,w.endAt⟩,⟨b.2.1,b.1⟩⟩,u⟩

theorem trial (n : Nat) (pos : 0<n) (z : RAM) (w : Candidate n z)
    (start : ∀ i, n≤i → i<limit n → dig z.mem i=0) :
    (Successful n ∧ ∃ y, Run 37 z 0 y ∧ Candidate n y) ∨
    (¬Successful n ∧ ∃ y, Run 37 z 153 y ∧ Candidate n y) :=
  search (P:=Avoids n) (I:=Candidate n) (fun _ t => t.counter)
    (tryCandidate n pos) (cycleCandidate n) z w (coversAll start)

end Ops
#print axioms Ops.trial

end TreeTape
