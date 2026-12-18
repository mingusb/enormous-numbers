import CanopyReach

/-! A consequence about unbounded search. Run a network on trial
values 0, 1, ... until its first success. Each failure is a genuine
descent step. The tree can thus pay for an answer far beyond the
finite interval of addresses that was explored. -/

namespace Canopy
open Classical
noncomputable section

def accepts (u : Scale) (q : Net) (p x : Nat) :=
  signal u q (initial p x (x+1))

def firstHit (u : Scale) (q : Net) (p m : Nat) :=
  accepts u q p m ∧ ∀ i, i < m → ¬ accepts u q p i

def advance (q : Net) : Net :=
  let a := Net.after 1 2
  let c := Net.deny a (.deny q q)
  .deny c c

variable {b u : Scale} {p x y m n : Nat} {q : Net}

theorem circuit : edges u (advance q) p y x ↔ y = x+1 ∧ ¬ accepts u q p x := by
  change (¬ (¬ (x+1 = y ∧ ¬ (_ ∧ _)) ∧ ¬ (x+1 = y ∧ ¬ (_ ∧ _)))) ↔ _
  by_cases h : y = x+1
  · subst y
    simp only [accepts, true_and, and_self, not_not]
  simp [Ne.symm h,h]

theorem steps (w : Growing b) (a : firstHit u q p m) (k : Nat) (x : Nat) (h : x+k = m) (n) :
    Acc (edges u (advance q) p) x ∧
    tower k (b n) ≤ run b (descend (edges u (advance q) p) x) n := by
  induction k generalizing x with
  | zero =>
    refine ⟨Acc.intro x ?_,atLeast w _ _⟩
    intro y e
    exact False.elim ((circuit.mp e).2 (by rw [Nat.add_zero] at h; rw [h]; exact a.1))
  | succ k ih =>
    obtain ⟨d,t⟩ := ih (x+1) (by omega)
    have e : Acc (edges u (advance q) p) x := by
      refine Acc.intro x ?_
      intro y g
      rw [(circuit.mp g).1]
      exact d
    have c : edges u (advance q) p (chosen x 0) x :=
      circuit.mpr ⟨rfl,a.2 _ (by omega)⟩
    exact ⟨e,Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) t)
      (followsEdge w e c (Nat.zero_le n)))⟩

theorem tower_order (k) (h : x ≤ y) : tower k x ≤ tower k y := by
  induction k with
  | zero => exact h
  | succ _ ih => exact Nat.pow_le_pow_right (by decide) ih

theorem tower_plus (k j z) : tower (k+j) z = tower j (tower k z) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,tower,ih,tower]

theorem race (w : Growing b) (t : Tree)
    (a : firstHit (run b t) q p m) (d : port (advance q)+1 < run b t n) (l : p ≤ n) :
    tower (m+3) (b n) < run b (reflect b t) n := by
  rw [tower_plus]
  exact Nat.lt_of_le_of_lt (tower_order _ (steps w a m 0 (Nat.zero_add m) n).2)
    (reflected w t _ d l (Nat.zero_le _))

end
end Canopy
