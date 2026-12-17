import ParityCharts

/-! An active trace on a single input. Only five ports and the sample
are varied. The unvaried port records the number being tested. -/

namespace Parity
open Classical
noncomputable section

attribute [local irreducible] depth Caucus.rounds Caucus.population

open Caucus (mark delegate group)

def hidden : List Port := [1,2,3,4,5]

def testRow (g : Locks.Gate) (p : Caucus.Vote) :=
  trace (shadow hidden true (wrap g p))

theorem inBank {g p} (a : Spectrum.binary g) (h : Caucus.ballot Caucus.rounds p) :
    bank (testRow g p) :=
  ⟨_,((test a h).image hidden true).raise room,rfl⟩

def board (i j : Nat) : Point :=
  (fun k => if k ∈ hidden then natKey j else natKey i, feed (Caucus.blank 0))

theorem fixedBoard (i j) : pull left (board i j) none = mark i := rfl

theorem otherBoard (i j) (x) : pull left (board i j) (group x) = mark j := by
  rcases x with ⟨(_|_),(_|_)⟩ <;> rfl

theorem linked (i j) : agree 5 1 (board i j) := rfl

theorem run {g p i} : testRow g p i = true ↔ ∃ j, p (delegate j) ∧ g i j := by
  rw [testRow,trace,decide_eq_true_eq]
  constructor
  · rintro ⟨_,s,⟨e,_⟩,d,⟨j,u⟩,a,b⟩
    have x : pull left s none = mark i := congrArg realize (e 0 (by decide)).symm
    exact ⟨j,connected d u ▸ b,(Caucus.result x u).mp a⟩
  rintro ⟨j,v,h⟩
  refine ⟨(board i j).2,board i j,⟨?_,by simp⟩,linked i j,
    ⟨j,otherBoard i j⟩,(Caucus.result (fixedBoard i j) (otherBoard i j)).mpr h,?_⟩
  · intro k b
    simp [board,b]
  rw [connected (linked i j) (otherBoard i j)]
  exact v

set_option exponentiation.threshold 131072 in
/-- Sixteen ports would provide too few projection rounds for this translation. -/
theorem sixteen : 2^(2^16) < Caucus.rounds := by
  have a : 2^16 < Caucus.fields.length*(Caucus.fields.length-1)/2 := by
    rw [Caucus.fieldCount]
    decide
  delta Caucus.rounds
  exact Nat.pow_lt_pow_right (by decide) a

end
end Parity
