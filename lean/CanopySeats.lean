import CanopyLayers

namespace Canopy.Bridge
open Galleries TreeColors
noncomputable section

attribute [local irreducible] depth backgrounds instruments duration hundredThirdEntry

theorem factorialEstimate {k n : Nat} (h : k ≤ n) : arrangements k ≤ n^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [arrangements,Nat.pow_succ]
    exact Nat.mul_le_mul (ih (Nat.le_of_succ_le h)) h

theorem polynomialEstimate (m w : Nat) (a : 25*m+2 ≤ 2^w) :
    (2^25)^m + 2 ≤ 2^(2^w) := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) a
  rw [Nat.pow_add,Nat.pow_mul] at b
  have v : 0 < (2^25)^m := Nat.pow_pos (by decide)
  omega

theorem allocation (m w : Nat) (d : m ≤ 2^25) (a : 25*m+2 ≤ 2^w) :
    arrangements m + 2 ≤ 2^(2^w) :=
  Nat.le_trans (Nat.add_le_add_right (factorialEstimate d) 2) (polynomialEstimate m w a)

theorem time {w} (h : 32 ≤ w) : depth + 2 ≤ duration w := by
  have a : 25*(2^25)+2 ≤ 2^w :=
    Nat.le_trans (by decide : 25*(2^25)+2 ≤ 2^32) (Nat.pow_le_pow_right (by decide) h)
  have d : arrangements (2^25) = depth := by delta depth; rfl
  have u : 2^(2^w) = duration w := by delta duration; rfl
  exact (congrArg (fun k => k+2 ≤ duration w) d).mp
    ((congrArg (fun m => arrangements (2^25)+2 ≤ m) u).mp
      (allocation (2^25) w (Nat.le_refl (2^25)) a))

def occurs (p : Plot Image) (k : Nat) := ∃ j, p (solid k) (solid j)
def available (p : Plot Image) := ∃ l, ∀ k, occurs p k → k < l

theorem fullRow :
    ∃ p k, printAt depth p ∧ available p ∧ occurs p k ∧
           hundredThirdEntry ≤ (k+1)*(k+1) := by
  obtain ⟨r,f,t,d,h⟩ := hundredThirdOptimum.1
  obtain ⟨s,u,e,g⟩ := seats h
  obtain ⟨m,b⟩ := d.2
  let mark := fun c : Cell => max c.1 c.2
  have a : s.map mark ≠ [] := by
    intro v
    have y := congrArg List.length v
    rw [List.length_map,g] at y
    have := hundredThirdLarge
    simp only [List.length_nil] at y
    omega
  obtain ⟨k,v,l⟩ := Exchanges.peak _ id a
  have q : hundredThirdEntry ≤ (k+1)*(k+1) := by
    rw [← g,← gridArea]
    refine u.length_le_of_subset ?_
    intro c w
    have j : max c.1 c.2 ≤ k := l _ (List.mem_map_of_mem w)
    exact inGrid.mpr ⟨Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) j),
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) j)⟩
  obtain ⟨⟨i,j⟩,r₀,rfl⟩ := List.mem_map.mp v
  have c : r (solid i) (solid j) := e _ r₀
  by_cases z : i ≤ j
  · have w : mark (i,j) = j := Nat.max_eq_right z
    refine ⟨turn r,_,t.reflect,⟨m,?_⟩,⟨i,by rw [w];exact c⟩,q⟩
    rintro a ⟨v,p⟩
    exact (b (v,a) p).2
  have w : mark (i,j) = i := Nat.max_eq_left (Nat.le_of_not_ge z)
  refine ⟨r,_,t,⟨m,?_⟩,⟨j,by rw [w];exact c⟩,q⟩
  rintro a ⟨v,p⟩
  exact (b (a,v) p).1

end
end Canopy.Bridge
