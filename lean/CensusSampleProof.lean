import CensusFinite

/-! One way to certify a shattered sample. All shattering witnesses
are comparison tools and do not take part in the construction. -/
namespace Census
open Classical
noncomputable section

def paired (n : Nat) (z : Tape) :=
  ∃ i, i < n ∧ z (2*i) = true ∧ z (2*i+1) = true

theorem localPair (n) : localTest (paired n) := by
  intro z
  refine ⟨2*n,?_⟩
  intro w e
  have e1 (i) (b : i < n) := e (2*i) (by omega)
  have e2 (i) (b : i < n) := e (2*i+1) (by omega)
  constructor
  · rintro ⟨i,l,a,b⟩
    exact ⟨i,l,(e1 i l).symm.trans a,(e2 i l).symm.trans b⟩
  rintro ⟨i,l,a,b⟩
  exact ⟨i,l,(e1 i l).trans a,(e2 i l).trans b⟩

def interleave (b : Tape) (i : Nat) := if i % 2 = 0 then false else b (i/2)

theorem evenBit (b i) : interleave b (2*i) = false := by
  rw [interleave,ite_eq_left (by omega)]

theorem oddBit (b i) : interleave b (2*i+1) = b i := by
  rw [interleave,ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

theorem pairRead (b i n) (l : i < n) :
    labels (paired n) (interleave b) (2*i) ↔ b i = true := by
  have no : ¬ paired n (interleave b) := by
    rintro ⟨j,_,h,_⟩
    rw [evenBit] at h
    contradiction
  have r : paired n (switchAt (interleave b) (2*i)) ↔ b i = true := by
    constructor
    · rintro ⟨j,_,a,t⟩
      by_cases h : i = j
      · subst j
        rw [switchAt,ite_eq_right (by omega),oddBit] at t
        exact t
      rw [switchAt,ite_eq_right (by omega),evenBit] at a
      contradiction
    intro e
    refine ⟨i,l,?_,?_⟩
    · rw [switchAt,ite_eq_left rfl,evenBit]
      rfl
    rw [switchAt,ite_eq_right (by omega),oddBit,e]
  simp only [labels,no,r,iff_false,not_not]

theorem completeSample {C n} (h : C (paired n)) : shattered C n := by
  refine ⟨fun i => 2*i,fun i j _ _ e => by dsimp only at e; omega,?_⟩
  intro b
  exact ⟨labels (paired n) (interleave b),
    ⟨paired n,interleave b,h,localPair n,fun _ => Iff.rfl⟩,fun i l => pairRead b i n l⟩

theorem dimensionAtLeast {C n} (c : covered C) (h : C (paired n)) : n ≤ dimension C :=
  (attained c (completeSample h)).2 _ (completeSample h)

end
end Census
