import Standalone

/-!
A check of Scott Aaronson's concrete example in comment 134 of
https://scottaaronson.blog/?p=4916#comment-1850411 .

Use the two-symbol, two-way, blank-tape step-count convention. Each table
has n working states. A halt instruction takes one step. Its final write and
move do not affect the running time. The n = 0 case has no bearing on the
comparison. The proof does not bound an oracle Busy Beaver hierarchy.
-/

namespace BlogExample
open Dovetail TreeColors TreeColors.Horizon

noncomputable section

def longest : List Machine → Nat
  | [] => 0
  | m :: ms => max (delay ⟨m, []⟩) (longest ms)

def BB (n : Nat) := longest (tables n)

theorem longest_le (xs : List Machine) (t : Nat) :
    longest xs ≤ t ↔ ∀ m ∈ xs, delay ⟨m, []⟩ ≤ t := by
  induction xs with
  | nil => simp [longest]
  | cons m ms ih => simp [longest, Nat.max_le, ih]

theorem job_table (m : Machine) (n : Nat) :
    m ∈ tables n ↔ m.length = n ∧ Job.valid ⟨m, []⟩ := by
  rw [memTables]
  constructor
  · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩

/-- Characterize BB by its least upper bound on actual halting times. -/
theorem bb_spec (n t : Nat) :
    BB n ≤ t ↔ ∀ m : Machine, m.length = n → Job.valid ⟨m, []⟩ →
      Stops ⟨m, []⟩ → run ⟨m, []⟩ t = none := by
  rw [BB,longest_le]
  constructor
  · intro h m a b c
    exact still (delay_spec c).1 (h m ((job_table _ _).mpr ⟨a,b⟩))
  · intro h m e
    obtain ⟨a,b⟩ := (job_table _ _).mp e
    by_cases c : Stops ⟨m, []⟩
    · exact (delay_spec c).2 _ (h m a b c)
    · rw [delay,dite_eq_right c]; exact Nat.zero_le _

theorem bb_le (n : Nat) : BB n ≤ waitFor n := by
  rw [BB,longest_le]
  intro m e
  obtain ⟨a,b⟩ := (job_table _ _).mp e
  have c : Job.cost ⟨m,[]⟩ ≤ n := by simp [Job.cost,a]
  exact Nat.le_trans (Nat.le_add_left _ _) (Horizon.haltCost b c)

theorem grow (k n : Nat) (hn : 0 < n) : n < rung k n :=
  Nat.lt_of_lt_of_le (above n) (atLeast k n hn)

theorem extend (k n i : Nat) (p : 0 < n) : n ≤ repeatOp (rung k) i n := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [repeatOp]
    exact Nat.le_trans ih (Nat.le_of_lt (grow _ _ (Nat.lt_of_lt_of_le p ih)))

theorem longer (k n i j : Nat) (p : 0 < n) (e : i ≤ j) :
    repeatOp (rung k) i n ≤ repeatOp (rung k) j n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [repeatOp]
    exact Nat.le_trans ih (Nat.le_of_lt
      (grow k _ (Nat.lt_of_lt_of_le p (extend k n j p))))

theorem levels (n i j : Nat) (p : 0 < n) (e : i ≤ j) : rung i n ≤ rung j n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (longer j n 1 n p p)

theorem iterations {i j x y : Nat} (a : x ≤ y) (b : i ≤ j) :
    repeatOp BB i x ≤ repeatOp waitFor j y := by
  have h : repeatOp BB i x ≤ repeatOp waitFor i y := by
    induction i with
    | zero => exact a
    | succ k ih =>
      rw [repeatOp, repeatOp]
      exact Nat.le_trans (bb_le _) (extensible (ih (Nat.le_of_succ_le b)))
  apply Nat.le_trans h
  induction b with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [repeatOp]
    exact Nat.le_trans ih (Nat.le_of_lt (above _))

theorem nested {n i y : Nat} (p : 2 ≤ y) (a : n ≤ y) (u : i ≤ waitFor y + 1) :
    repeatOp BB i n ≤ reach y := by
  have pos : 0 < y := Nat.lt_of_lt_of_le (by decide : 0 < 2) p
  have w : waitFor y + 1 ≤ rung 1 y :=
    Nat.le_trans (above (waitFor y)) (longer 0 y 2 y pos p)
  have l : n ≤ rung 1 y := Nat.le_trans a (Nat.le_of_lt (grow 1 y pos))
  have e : repeatOp BB i n ≤ rung 1 (rung 1 y) := iterations l (Nat.le_trans u w)
  have z : rung 1 (rung 1 y) ≤ rung 2 y := longer 1 y 2 y pos p
  exact Nat.le_trans e (Nat.le_trans z (levels y 2 y pos p))

attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry
  hundredSeventhEntry zeros105 rush distance Horizon.span Canopy.Witness.K

set_option exponentiation.threshold 1024 in
theorem large : 2^1000 ≤ hundredFifthEntry := by
  have step (k : Nat) : hundredFourthEntry + k ≤
       repeatOp Canopy.Witness.K k hundredFourthEntry := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      exact Nat.lt_of_le_of_lt ih (Fusion.Bridge.kGrows _ (Nat.le_trans (Nat.le_add_right _ _) ih))
  have lo := Nat.add_le_add hundredFourthLarge hundredFourthLarge
  have p : 512 ≤ zeros105 := Nat.le_trans (Nat.le_trans lo (step _))
    (Nat.le_of_lt (Nat.lt_trans hundredFifthSpan.1 hundredFifthSpan.2))
  have e : 2^1000 ≤ 10^512 := by decide +kernel
  have q := Nat.le_trans e (Nat.pow_le_pow_right (by decide : 0 < 10) p)
  exact Nat.le_trans q (Nat.le_trans (Nat.le_of_lt hundredFifthMargins.1) (Nat.sub_le _ _))

theorem under106 : distance hundredFifthEntry < hundredSixthEntry :=
  Nat.lt_trans hundredSixthDepth.2.2 (Nat.lt_trans Nat.lt_two_pow_self
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self hundredSixthScale))

theorem reduce {m n i a b : Nat} (hm : m ≤ a) (hn : n ≤ a)
    (hi : i ≤ BB m + 1) (ha : 256 ≤ a) (w : a < rush a)
    (h : distance a < b) : repeatOp BB i n < b := by
  have z := Nat.le_of_lt w
  have v := Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 256) ha) z
  have u := Nat.le_trans hi (Nat.add_le_add_right
    (Nat.le_trans (bb_le _) (extensible (Nat.le_trans hm z))) 1)
  unfold distance at h
  exact Nat.lt_of_le_of_lt (nested v (Nat.le_trans hn z) u) h

theorem cover {m n i : Nat} (hm : m ≤ hundredFifthEntry) (hn : n ≤ hundredFifthEntry)
    (hi : i ≤ BB m + 1) : repeatOp BB i n < hundredSixthEntry :=
  reduce hm hn hi hundredFifthLarge hundredSixthDepth.1 under106

theorem scott : repeatOp BB (BB 100) 100 < hundredSixthEntry ∧
    hundredSixthEntry < hundredSeventhEntry := by
  have p := Nat.le_trans (by decide : 100 ≤ 256) hundredFifthLarge
  exact ⟨cover p p (Nat.le_add_right (BB 100) 1), hundredSeventhWins⟩

theorem extra : repeatOp BB (BB 100 + 1) 100 < hundredSeventhEntry := by
  have p := Nat.le_trans (by decide : 100 ≤ 256) hundredFifthLarge
  exact Nat.lt_trans (cover p p (Nat.le_refl _)) hundredSeventhWins

theorem giant : repeatOp BB (BB (2^1000) + 1) (2^1000) < hundredSeventhEntry :=
  Nat.lt_trans (cover large large (Nat.le_refl _)) hundredSeventhWins

#print axioms bb_spec
#print axioms cover
#print axioms scott
#print axioms extra
#print axioms giant

end
end BlogExample
