import ColorDenominator

namespace TreeColors
noncomputable section
namespace Dyadic

theorem refines {n p q i : Nat} (a : 2 ≤ q) (b : q*q^n < den i) :
    Inside n p q (i+1) ∨ Miss n p q (i+1) := by
  have c := (growth i).2
  have d := Nat.mul_pos (by omega : 0 < q) (Nat.pow_pos (n:=n) (by omega : 0 < q))
  by_cases m : p*den i*q^n + den i ≤ num i*q*q^n
  · right
    unfold Miss
    rw [split,num]
    have := Nat.mul_le_mul_right (stride i) m
    left; grind
  have u := Nat.mul_le_mul_right (stride i)
    (Nat.succ_le_of_lt (Nat.lt_of_not_ge m))
  by_cases l : p*den i*q^n ≤ num i*q*q^n + den i
  · left
    have := Nat.mul_le_mul_right (stride i) l
    unfold Inside
    rw [split,num]
    constructor <;> grind
  have := Nat.mul_le_mul_right (stride i)
    (Nat.succ_le_of_lt (Nat.lt_of_not_ge l))
  right
  unfold Miss
  rw [split,num]
  right; grind

theorem small (i) : num i+1 ≤ den i := by
  induction i with
  | zero => change 1+1 ≤ 16;decide
  | succ i ih =>
    have u := growth i
    have := Nat.mul_le_mul_right (stride i) ih
    rw [split,num]
    grind

theorem test {n q} (a : 2 ≤ q) :
    Good n q ↔ ∃ p ≤ q, Inside n p q (q*q^n+1) := by
  constructor
  · rintro ⟨_,p,j,h⟩
    have u : p ≤ q := by
      apply Nat.le_of_not_gt
      intro k
      have w := Nat.mul_le_mul_right (den j*q^n) (Nat.succ_le_of_lt k)
      have x := Nat.mul_le_mul_right (q*q^n) (small j)
      have y := Nat.le_mul_of_pos_right (den j) (Nat.pow_pos (n:=n) (by omega : 0 < q))
      unfold Inside at h
      grind
    have t := (growth (q*q^n)).1
    exact ⟨p,u,(refines (n:=n) (p:=p) (i:=q*q^n) a (by omega)).resolve_right
      (fun z => incompatible z h)⟩
  rintro ⟨p,_,v⟩
  exact ⟨a,p,_,v⟩

end Dyadic

end
end TreeColors
