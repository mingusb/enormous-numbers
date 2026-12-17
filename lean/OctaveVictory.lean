import OctaveGain
import BinderyUpper
import ColorBindery

namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

theorem ninetyEighthMinimum : Bindery.feasible Bindery.catalogues ninetyEighthEntry ∧
    ∀ n, Bindery.feasible Bindery.catalogues n → ninetyEighthEntry ≤ n :=
  Bindery.optimum _

theorem ninetyEighthExact {b a d} (p : Bindery.names b a) (l : 2^d ≤ a.length)
    (u : a.length ≤ 2^(d+1)) :
    Bindery.minimum b + 2^(d+1) = (d+2)*a.length := Bindery.sharp p l u

theorem ninetyEighthEncoding (s : Bindery.Spin) :
    Bindery.plant (Bindery.unplant s) = s := Bindery.right _

theorem ninetyEighthSeeds : Bindery.seed.length = 7228 := Bindery.seedSize

theorem ninetyEighthInterpreter {n r} (v : Locks.made r n) :
    Bindery.visible r (2*n) := Bindery.simulate v

theorem ninetyEighthFiles : ∃ n, ninetySeventhEntry ≤ n ∧
    Bindery.included Bindery.catalogues (Octave.limit n + 1) := Octave.visible

namespace Summit

def rank98 := Octave.tune (step (count rank97))

theorem doubleRow98 {x} (h : 256 ≤ x) : 2*step (count rank97) x < rank98 x :=
  Octave.swift _ (Chime.rowSpeed rank97) _ h

theorem beyond98 {x} (h : 256 ≤ x) : step (count rank97) x < rank98 x := by
  have := doubleRow98 h
  omega

theorem higher98 : Higher rank97 rank98 := by
  intro x h
  have := doubleRow98 h
  have := indexUnder rank97 h
  omega

theorem extra98 {x i} (h : 256 ≤ x) (u : i < step (count rank97) x) :
    2 * Octave.part i (step (count rank97)) x < rank98 x :=
  Octave.ahead (Chime.rowSpeed rank97) h u

theorem cost98 {x} (w : fits x ninetySeventhEntry) :
    let d := step (count rank98) x
    d*2^d + 2*(d+1) ≤ ninetyEighthEntry := by
  obtain ⟨n,a,h⟩ := ninetyEighthFiles
  have e := Octave.measure ⟨w.1,Nat.le_trans w.2 a⟩
  exact Bindery.forced h (Nat.succ_le_succ e)

theorem measured98 {x} (w : fits x ninetySeventhEntry) :
    2^(step (count rank98) x) < ninetyEighthEntry := by
  have h := cost98 w
  let d := step (count rank98) x
  have s : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) (rowDoubles rank98 w.1)
  have p : 2^d ≤ d*2^d := Nat.le_mul_of_pos_left _ s
  change d*2^d + 2*(d+1) ≤ ninetyEighthEntry at h
  change 2^d < _
  omega

theorem transfer98 {x} (w : fits x ninetySeventhEntry) :
    fits (step (count rank98) x) ninetyEighthEntry ∧
    step (count rank98) x < ninetyEighthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured98 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank98 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem ninetyEighthJump :
    repeatOp unit (Summit.count Summit.rank98 ninetySeventhEntry) ninetySeventhEntry < ninetyEighthEntry :=
  (Summit.transfer98 ⟨ninetySeventhLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyEighthWins : ninetySeventhEntry < ninetyEighthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetySeventhLarge))
    (Fresh.single ninetySeventhLarge PlotScale.ninetyEighthJump)

theorem ninetyEighthWider : Altitude.Wider ninetySixthEntry ninetySeventhEntry ninetyEighthEntry :=
  Fresh.shift ninetySixthLarge ninetySeventhWins (Fresh.single ninetySeventhLarge PlotScale.ninetyEighthJump)

theorem ninetyEighthLarge : 256 ≤ ninetyEighthEntry :=
  Nat.le_trans ninetySeventhLarge (Nat.le_of_lt ninetyEighthWins)

end
end TreeColors
