import ReturnExact

namespace ReturnLaw

def ExactMinimum (ns : List Nat) (m : Nat) : Prop :=
  Feasible ns m ∧ Terminal ns m ∧ 0 < m ∧
  (∀ k, Terminal ns k ↔ 0 < k ∧ m ∣ k) ∧
  ∀ k, Feasible ns k ↔ 0 < k ∧ m ∣ k

theorem leastPrice (ns : List Nat) : ExactMinimum ns (price ns) := by
  have f : Feasible ns (price ns) := ⟨sample ns, represents ns,
    (sampleSize ns).trans (optimum ns).symm⟩
  have t := forget f
  refine ⟨f,t,t.1,?_,?_⟩
  · intro k
    rw [oneQuestion, optimum, complete]
  · intro k
    rw [optimum, complete]

theorem minAgainst {ns : List Nat} {k : Nat} (e : Terminal ns k) : price ns ≤ k :=
  Nat.le_of_dvd e.1 (((leastPrice ns).2.2.2.1 k).mp e).2

theorem atLeastHalf {n : Nat} : 2^n ≤ price [n] := by
  rw [optimum]
  change 2^n ≤ 2^(2*n-ones n+0)
  exact Nat.pow_le_pow_right (by decide) (by have := digitLimit n; omega)

theorem includes {n : Nat} {ns : List Nat} (e : n ∈ ns) : price [n] ∣ price ns := by
  rw [optimum, optimum]
  apply Nat.pow_dvd_pow
  unfold cost
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have p := List.mem_map_of_mem (f:=fun j => 2*j-ones j) e
  generalize (List.map _ ns) = l at *
  induction l with
  | nil => cases p
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp p with h|h
    · exact Nat.le_trans (Nat.le_of_eq h) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem moreQuestions {n : Nat} {ns : List Nat} (e : n ∈ ns) : price [n] ≤ price ns :=
  Nat.le_of_dvd (leastPrice ns).2.2.1 (includes e)

end ReturnLaw
