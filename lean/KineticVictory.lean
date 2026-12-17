import ColorKinetic
import KineticReach

/-! The definition in ColorKinetic and the simulation have separate imports.
Only the comparison sees both. -/
namespace TreeColors
noncomputable section
open ArrowRows

namespace Fresh
open PlotScale Summit

theorem shift {a b c : Nat} (w : 256 ≤ a) (s : a < b) (t : unit b < c) :
    Altitude.Wider a b c := by
  have h : 2 ≤ b := by omega
  have p : b*b ≤ unit b := levels h (Nat.zero_le _) b
  have v : 2*b ≤ b*b := Nat.mul_le_mul_right _ h
  have u : 1*c ≤ a*c := Nat.mul_le_mul_right _ (by omega : 1 ≤ a)
  rw [Nat.one_mul] at u
  constructor <;> omega

theorem single {r : Rate} {b c} (w : 256 ≤ b) (t : step (count r) b < c) :
    unit b < c := by
  have v := (Altitude.regular (r b)).1 b (by omega)
  exact Nat.lt_of_le_of_lt (reps ⟨w,Nat.le_refl _⟩ (by
    change 1 ≤ Altitude.scale (r b) b
    omega)) t

end Fresh

theorem ninetySecondConfigurations (l) :
    (Kinetic.arrangements l).Nodup ∧ (Kinetic.arrangements l).length = Kinetic.total l :=
  ⟨Kinetic.distinct l,Kinetic.exactCount l⟩

theorem ninetySecondSimulation : 2^ninetyFirstEntry < ninetySecondEntry :=
  Kinetic.victory91

theorem ninetySecondBound :
    2^(step (Summit.count (fun n => Altitude.scale (2^Parcels.run n) n))
        ninetyFirstEntry) < ninetySecondEntry := Kinetic.speed

theorem Summit.transfer92 {x} (w : fits x ninetyFirstEntry) :
    fits (step (count rank92) x) ninetySecondEntry ∧
    step (count rank92) x < ninetySecondEntry :=
  carry w row92 (Nat.lt_trans Nat.lt_two_pow_self ninetySecondBound)

namespace PlotScale
theorem ninetySecondJump :
    repeatOp unit (Summit.count Summit.rank92 ninetyFirstEntry) ninetyFirstEntry < ninetySecondEntry :=
  (Summit.transfer92 ⟨ninetyFirstLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetySecondWins : ninetyFirstEntry < ninetySecondEntry :=
  Nat.lt_trans Nat.lt_two_pow_self ninetySecondSimulation

theorem ninetySecondWider : Altitude.Wider ninetiethEntry ninetyFirstEntry ninetySecondEntry :=
  Fresh.shift ninetiethLarge ninetyFirstWins (Fresh.single ninetyFirstLarge PlotScale.ninetySecondJump)

theorem ninetySecondLarge : 256 ≤ ninetySecondEntry :=
  Nat.le_trans ninetyFirstLarge (Nat.le_of_lt ninetySecondWins)

end
end TreeColors
