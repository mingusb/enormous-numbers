import ParityBallot

namespace Parity
open Classical
noncomputable section

open Caucus (Role)
open Tickets.Axis
attribute [local irreducible] depth Caucus.rounds Tickets.height

def left : Chart
  | none => 0
  | some (false,false) => 1
  | some (false,true) => 2
  | some (true,false) => 3
  | some (true,true) => 4

def right : Chart
  | none => 5
  | some p => left (some p)

theorem lChart : faithful left := by
  rintro (_|⟨(_|_),(_|_)⟩) (_|⟨(_|_),(_|_)⟩) <;> decide

theorem rChart : faithful right := by
  rintro (_|⟨(_|_),(_|_)⟩) (_|⟨(_|_),(_|_)⟩) <;> decide

theorem connected {s : Point} {j : Nat} (b : agree 5 1 s)
    (q : ∀ a, pull left s (Caucus.group a) = Caucus.mark j) :
    pull right s = Caucus.delegate j := by
  funext k
  rcases k with (_|⟨(_|_),(_|_)⟩)
  · exact (congrArg realize b).trans (q north)
  · exact q north
  · exact q east
  · exact q south
  exact q west

theorem spaceBound {m d : Nat} (q : m + 4 ≤ d) : 6 + 2^m + 1 ≤ 2^d := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) q
  rw [Nat.pow_add] at a
  have b : 0 < 2^m := Nat.pow_pos (by decide)
  omega

set_option exponentiation.threshold 131072 in
theorem room : 6 + Caucus.rounds + 1 ≤ depth := by
  have h : Caucus.fields.length * (Caucus.fields.length-1) / 2 + 4 ≤ 2^17 := by
    rw [Caucus.fieldCount]
    decide
  delta depth Caucus.rounds
  exact spaceBound h

def wrap (g : Locks.Gate) (p : Caucus.Vote) : Tensor :=
  fun s => agree 5 1 s ∧ Caucus.equal (pull left s) ∧
    Caucus.affirm g (pull left s) ∧ p (pull right s)

theorem test {g p} (a : Spectrum.binary g) (h : Caucus.ballot Caucus.rounds p) :
    pool (6 + Caucus.rounds) (wrap g p) := by
  have u := ballot h right rChart
  have v := ballot ((Caucus.matching a).later
    (Nat.le_trans (Nat.le_add_right _ 4) Caucus.room)) left lChart
  have t := ballot (Caucus.sameNumber.later (Nat.zero_le Caucus.rounds)) left lChart
  exact (first (p:=agree 5 1) (.inr (.inl ⟨_,_,rfl⟩)) _).times (t.times (v.times u))
end
end Parity
