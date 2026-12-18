import ReturnCounts

namespace ReturnLaw

def bin (n k : Nat) : Nat := hits (words n) fun w => decide (heads w = k)
def central (n : Nat) : Nat := bin (2*n) n

theorem pascal (n k : Nat) : bin (n+1) (k+1) = bin n (k+1) + bin n k := by
  unfold bin
  rw [words, hitsAppend, hitsMap, hitsMap]
  congr 1
  · exact hitsCongr fun x _ => by simp [heads]
  · exact hitsCongr fun x _ => by simp [heads, Nat.add_comm 1]

theorem leftCol (n : Nat) : bin n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold bin at *
    rw [words, hitsAppend, hitsMap, hitsMap, hitsNone (q := _ ∘ (true :: ·)) (by simp [heads]),
      Nat.add_zero]
    exact (hitsCongr (fun x _ => by simp [heads])).trans ih

theorem topRow (k : Nat) : bin 0 (k+1) = 0 := by
  simp [bin, hits, words, heads]

theorem pointed (n k : Nat) : (k+1) * bin (n+1) (k+1) = (n+1) * bin n k := by
  induction n generalizing k with
  | zero =>
    rw [pascal, topRow]
    cases k with
    | zero => rfl
    | succ k => rw [topRow, Nat.add_zero, Nat.mul_zero, Nat.mul_zero]
  | succ n ih =>
    rw [pascal, Nat.mul_add, ih, Nat.succ_mul k, Nat.succ_mul (n+1), ← Nat.add_assoc]
    cases k with
    | zero => simp [leftCol]
    | succ k => rw [ih k, ← Nat.mul_add, ← pascal]

theorem offCenter (n : Nat) : (n+1) * bin (2*n+1) n = (2*n+1) * central n := by
  have h : n * bin (2*n+1) n + (2*n+1) * central n =
      (2*n+1) * bin (2*n+1) n := by
    cases n with
    | zero => rfl
    | succ n => rw [pointed, central, ← Nat.mul_add, Nat.add_comm (bin _ n), ← pascal]
  apply Nat.add_left_cancel (n := n * bin (2*n+1) n)
  rw [h, ← Nat.add_mul, show 2*n+1 = n + (n+1) by omega]

theorem centralStep (n : Nat) :
    (n+1) * central (n+1) = 2 * ((2*n+1) * central n) := by
  change (n+1) * bin (2*(n+1)) (n+1) = _
  rw [show 2*(n+1) = 2*n+1+1 by omega, pointed,
    show 2*n+1+1 = 2*(n+1) by omega, Nat.mul_assoc 2, offCenter]

end ReturnLaw
