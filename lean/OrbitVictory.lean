import OrbitGrowth
import ColorRectangles

namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

attribute [local irreducible] Caucus.rounds Caucus.population Parity.depth hundredthEntry
  hundredFirstEntry Parity.width

theorem hundredFirstExact (n) : Parity.rank (Parity.short n) = 2^n := Parity.dimension n

theorem hundredFirstAttained :
    ∃ l, Parity.correct (Parity.span Parity.bank) l ∧ l.length = 2^Parity.width Parity.bank ∧
      ∀ u, Parity.correct (Parity.span Parity.bank) u → l.length ≤ u.length := by
  rw [Parity.shiftSpace Parity.cutoff]
  generalize Parity.width Parity.bank = n
  refine ⟨_,Parity.fullBoard n,?_,?_⟩
  · simp [Parity.allRows,Parity.chainCount]
  intro u p
  simpa [Parity.allRows,Parity.chainCount] using Parity.lower p

theorem hundredFirstWidth : Parity.bound Parity.bank (Parity.width Parity.bank) ∧
    ∀ n, Parity.bound Parity.bank n → Parity.width Parity.bank ≤ n := Parity.attained Parity.cutoff

theorem hundredFirstCount : hundredFirstEntry = 2^Parity.width Parity.bank := by
  unfold hundredFirstEntry Parity.total
  exact Parity.exactRank Parity.cutoff

theorem hundredFirstRounds :
    2^(2^16) < Caucus.rounds ∧ 6 + Caucus.rounds + 1 ≤ Parity.depth :=
  ⟨Parity.sixteen,Parity.room⟩

theorem hundredFirstTransfer {p g} (h : Caucus.ballot Caucus.rounds p) (a : Spectrum.binary g) :
    ∃ r, Parity.bank r ∧ ∀ i, r i = true ↔ ∃ j, p (Caucus.delegate j) ∧ g i j :=
  ⟨_,Parity.inBank a h,fun _ => Parity.run⟩

theorem hundredFirstPrice : ∃ n, hundredthEntry ≤ n ∧ Orbit.limit n < Parity.width Parity.bank := by
  have pos (a m : Nat) (v : 256 ≤ a) (e : a = 3^m) : 0 < m := by
    cases m with
    | zero => rw [e] at v; contradiction
    | succ k => exact Nat.zero_lt_succ k
  have b := pos _ _ hundredthLarge hundredthCommittees
  rw [hundredthCommittees]
  exact Parity.prices Orbit.encoded b

namespace Summit

def rank101 := Orbit.flight (step (count rank100))

theorem doubleRow101 {x} (h : 256 ≤ x) : 2*step (count rank100) x < rank101 x :=
  Orbit.swift _ (Chime.rowSpeed rank100) _ h

theorem beyond101 {x} (h : 256 ≤ x) : step (count rank100) x < rank101 x := by
  have := doubleRow101 h
  omega

theorem higher101 : Higher rank100 rank101 := by
  intro x h
  have := doubleRow101 h
  have := indexUnder rank100 h
  omega

theorem extra101 {x i} (h : 256 ≤ x) (u : i < step (count rank100) x) :
    2 * Orbit.circuit (Orbit.beyond Substitution.cross) Strata.ring i Spectrum.chorus
      (Spectrum.chorus Cadence.sweep) Cadence.flight (step (count rank100)) x < rank101 x :=
  Orbit.root.next.higher Substitution.ground Strata.base Spectrum.diagonal.more
    Cadence.takesOff (Chime.rowSpeed rank100) h u

theorem extent101 {x} (w : fits x hundredthEntry) :
    2^(step (count rank101) x) + 1 < Parity.width Parity.bank := by
  obtain ⟨m,h,g⟩ := hundredFirstPrice
  exact Nat.lt_of_le_of_lt (Orbit.measure ⟨w.1,Nat.le_trans w.2 h⟩) g

theorem tiles101 {x} (w : fits x hundredthEntry) :
    2^(2^(step (count rank101) x) + 1) < hundredFirstEntry := by
  rw [hundredFirstCount]
  exact Nat.pow_lt_pow_right (by decide) (extent101 w)

theorem measured101 {x} (w : fits x hundredthEntry) :
    2^(step (count rank101) x) < hundredFirstEntry :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_succ _) Nat.lt_two_pow_self) (tiles101 w)

theorem transfer101 {x} (w : fits x hundredthEntry) :
    fits (step (count rank101) x) hundredFirstEntry ∧
    step (count rank101) x < hundredFirstEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured101 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank101 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem hundredFirstJump :
    repeatOp unit (Summit.count Summit.rank101 hundredthEntry) hundredthEntry < hundredFirstEntry :=
  (Summit.transfer101 ⟨hundredthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredFirstWins : hundredthEntry < hundredFirstEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredthLarge))
    (Fresh.single hundredthLarge PlotScale.hundredFirstJump)

theorem hundredFirstWider : Altitude.Wider ninetyNinthEntry hundredthEntry hundredFirstEntry :=
  Fresh.shift ninetyNinthLarge hundredthWins (Fresh.single hundredthLarge PlotScale.hundredFirstJump)

theorem hundredFirstLarge : 256 ≤ hundredFirstEntry :=
  Nat.le_trans hundredthLarge (Nat.le_of_lt hundredFirstWins)

end
end TreeColors
