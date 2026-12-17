import CensusAchieved

/-! Arrow bounds for the comparison. The incidence construction has
already been fixed independently of every earlier entry. -/
namespace TreeColors
noncomputable section
namespace Summit
open ArrowRows PlotScale

def climbRow (a : Rate) (x : Nat) := repeatOp (step (count a)) x x
def rank93 := climbRow rank92

theorem rowDoubles (a : Rate) {x} (h : 256 ≤ x) : 2*x < step (count a) x := by
  have g := (Altitude.regular (a x)).1 x (by omega)
  have c : 1 ≤ count a x := by change 1 ≤ Altitude.scale (a x) x; omega
  have p : x*x ≤ unit x := levels (by omega) (Nat.zero_le _) x
  have m := Nat.mul_le_mul_right x (by omega : 3 ≤ x)
  have e : unit x ≤ step (count a) x := reps ⟨h,Nat.le_refl _⟩ c
  omega

theorem climbMore (a : Rate) {x} (h : 256 ≤ x) : 2*step (count a) x < climbRow a x := by
  let f := step (count a)
  have base : 256 ≤ f x := by have := rowDoubles a h; unfold f; omega
  have tail : ∀ i, 2*f x < repeatOp f (i+2) x := by
    intro i
    induction i with
    | zero => exact rowDoubles a base
    | succ i ih =>
      have w := rowDoubles a (show 256 ≤ repeatOp f (i+2) x from by omega)
      exact Nat.lt_trans ih (show repeatOp f (i+2) x < f (repeatOp f (i+2) x) from by
        change 2 * _ < f _ at w
        omega)
  have u := tail (x-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ x)] at u
  exact u

theorem higherClimb (a : Rate) : Higher a (climbRow a) := by
  intro x h
  have b := indexUnder a h
  have d := climbMore a h
  omega

theorem beyondClimb (a : Rate) {x} (h : 256 ≤ x) :
    step (count a) x < climbRow a x := by
  have := climbMore a h
  omega

theorem higher93 : Higher rank92 rank93 := higherClimb rank92

theorem beyond93 {x} (h : 256 ≤ x) : step (count rank92) x < rank93 x :=
  beyondClimb rank92 h

end Summit
end
end TreeColors
