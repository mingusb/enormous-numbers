import ColorLayers

namespace TreeColors
noncomputable section
namespace Orders
open Perm

/-- The array of values. In an upward join, translate the second
block. In a downward join, translate the first one. -/
def value : Perm → Nat → Nat
  | point,_ => 0
  | fork s u v,i =>
      if i < width u then value u i + (if s then width v else 0)
      else value v (i-width u) + (if s then 0 else width u)

theorem below {p i} (h : i < width p) : value p i < width p := by
  induction p generalizing i with
  | point => exact Nat.zero_lt_one
  | fork s a b x y =>
    rw [width] at h ⊢
    rw [value]
    by_cases t : i < width a
    · have l := x t
      rw [ite_eq_left t]; cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
    have l := y (show i-width a < width b by omega)
    rw [ite_eq_right t]; cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem ranks {p i j} (l : i < j) (t : j < width p) :
    if inv p i j then value p j < value p i else value p i < value p j := by
  induction p generalizing i j with
  | point => change j < 1 at t;omega
  | fork s a b x y =>
    rw [width] at t
    rw [inv,value,value]
    by_cases h : j < width a
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (show i < width a by omega)]
      have e := x l h
      split at e <;> split <;> first | omega | contradiction
    rw [ite_eq_right h,ite_eq_right h]
    by_cases m : i < width a
    · rw [ite_eq_left m,ite_eq_left m]
      have u := below m
      have v := below (show j-width a < width b by omega)
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    rw [ite_eq_right m,ite_eq_right m]
    have e := y (show i-width a < j-width a by omega) (by omega)
    split at e <;> split <;> first | omega | contradiction

theorem space {t x} (p : ∀ a ∈ x, a ≤ t) :
    width (layers x) ≤ 1 + (t+1)*x.length := by
  induction x with
  | nil => exact Nat.le_of_eq (by simp [layers,width])
  | cons a x ih =>
    have k := ih (fun _ e => p _ (List.mem_cons_of_mem _ e))
    have q := p a List.mem_cons_self
    rw [layers,width,length,List.length_cons,Nat.mul_succ]
    omega

theorem coding : Coding Words.Fits Words.Small Pattern Small code 0 := by
  constructor
  · intro t j x _ _ l s
    have q := Nat.le_trans (space s.2) (Nat.add_le_add_left (Nat.mul_le_mul_left _ s.1) _)
    rw [Small,code,width,length,Nat.pow_two,Nat.add_mul,Nat.mul_add]
    rw [Nat.add_mul] at q
    omega
  intro i j x y h _ p
  exact forces h p

theorem packed (n : Nat) : bank Words.run n n - n ≤ run n := by
  obtain ⟨x,e,_⟩ := pack coding (fun t => (Words.exactRun t).1) n n (Nat.zero_le _) (Nat.le_refl _)
  exact (exactRun n).2 _ ⟨x,e⟩

theorem lower {n} (p : 4 ≤ n) : repeatOp PlotScale.unit n n < run n :=
  Nat.lt_of_lt_of_le (PlotScale.manyBlocks (fun _ e => PlotScale.wordsGrow e) p
    (by omega : 0 < n)) (packed n)

end Orders

theorem twentyFifthLarge : 256 ≤ twentyFifthEntry :=
  Nat.le_trans twentyFourthLarge (Nat.le_of_lt twentyFifthWins)

namespace PlotScale
theorem twentySixthJump : repeatOp unit twentyFifthEntry twentyFifthEntry < twentySixthEntry :=
  Orders.lower (Nat.le_trans (by decide : 4 ≤ 256) twentyFifthLarge)
end PlotScale

theorem twentySixthWins : twentyFifthEntry < twentySixthEntry := by
  have h : 4 ≤ twentyFifthEntry := Nat.le_trans (by decide) twentyFifthLarge
  exact Nat.lt_trans (PlotScale.steps h (by omega : 0 < twentyFifthEntry))
    PlotScale.twentySixthJump


end
end TreeColors
