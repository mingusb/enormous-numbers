import SubstitutionGrowth
import ColorTurnstile

namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

theorem ninetyNinthContinuations (n) :
    Tickets.representatives (Tickets.readable n) ([n]::Tickets.choices n) :=
  Tickets.enumeration n

theorem ninetyNinthExact (n) : Tickets.memory n = 2^n+1 := Tickets.exactStates n

theorem ninetyNinthEncoding (s : Tickets.Address) : Tickets.write (Tickets.read s) = s :=
  Tickets.writeRead s

theorem ninetyNinthCards : Tickets.cards.length = 109 := Tickets.cardsSize

theorem ninetyNinthNetwork {n e} (h : e ∈ Bindery.nest Bindery.seed n) :
    Tickets.measured e (3*n) := Tickets.translation h

theorem ninetyNinthTime :
    ∃ m, ninetyEighthEntry ≤ m ∧ Substitution.limit m < Tickets.supply Tickets.schedule :=
  Substitution.duration

theorem ninetyNinthReader :
    ninetyNinthEntry = 2^Tickets.supply Tickets.schedule + 1 := Tickets.exactStates _

attribute [local irreducible] Tickets.schedule Tickets.supply ninetyNinthEntry

namespace Summit

def rank99 := Substitution.stepUp (step (count rank98))

theorem doubleRow99 {x} (h : 256 ≤ x) : 2*step (count rank98) x < rank99 x :=
  Substitution.swift _ (Chime.rowSpeed rank98) _ h

theorem beyond99 {x} (h : 256 ≤ x) : step (count rank98) x < rank99 x := by
  have := doubleRow99 h
  omega

theorem higher99 : Higher rank98 rank99 := by
  intro x h
  have := doubleRow99 h
  have := indexUnder rank98 h
  omega

theorem extra99 {x i} (h : 256 ≤ x) (u : i < step (count rank98) x) :
    2 * Substitution.recur (Substitution.cross Strata.ring) Spectrum.chorus i
      (Spectrum.chorus Cadence.sweep) Cadence.flight (step (count rank98)) x < rank99 x :=
  Substitution.ground.next.higher Strata.base Spectrum.diagonal.more Cadence.takesOff
    (Chime.rowSpeed rank98) h u

theorem duration99 {x} (w : fits x ninetyEighthEntry) :
    2^(step (count rank99) x) + 2 ≤ Tickets.supply Tickets.schedule := by
  obtain ⟨m,h,g⟩ := ninetyNinthTime
  exact Nat.le_trans (Nat.succ_le_succ
    (Substitution.measure ⟨w.1,Nat.le_trans w.2 h⟩)) g

theorem liftStates {a d k : Nat} (h : a = 2^k+1) (v : d ≤ k) : 2^d < a := by
  rw [h]
  exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) v)

theorem state99 {x} (w : fits x ninetyEighthEntry) :
    2^(2^(step (count rank99) x)+2) < ninetyNinthEntry :=
  liftStates ninetyNinthReader (duration99 w)

theorem measured99 {x} (w : fits x ninetyEighthEntry) :
    2^(step (count rank99) x) < ninetyNinthEntry :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) Nat.lt_two_pow_self) (state99 w)

theorem transfer99 {x} (w : fits x ninetyEighthEntry) :
    fits (step (count rank99) x) ninetyNinthEntry ∧
    step (count rank99) x < ninetyNinthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured99 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank99 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem ninetyNinthJump :
    repeatOp unit (Summit.count Summit.rank99 ninetyEighthEntry) ninetyEighthEntry < ninetyNinthEntry :=
  (Summit.transfer99 ⟨ninetyEighthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyNinthWins : ninetyEighthEntry < ninetyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyEighthLarge))
    (Fresh.single ninetyEighthLarge PlotScale.ninetyNinthJump)

theorem ninetyNinthWider : Altitude.Wider ninetySeventhEntry ninetyEighthEntry ninetyNinthEntry :=
  Fresh.shift ninetySeventhLarge ninetyEighthWins (Fresh.single ninetyEighthLarge PlotScale.ninetyNinthJump)

theorem ninetyNinthLarge : 256 ≤ ninetyNinthEntry :=
  Nat.le_trans ninetyEighthLarge (Nat.le_of_lt ninetyNinthWins)

end
end TreeColors
