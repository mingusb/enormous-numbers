import ColorCoagulation

/-! A finite check of the number of channels and the first two pulses.
Cardinalities can be computed without evaluating any reaction. -/
namespace Fusion

set_option maxRecDepth 4096 in
theorem channelCount : medium.length = 262 := by rfl

set_option exponentiation.threshold 68644 in
theorem startCount : patterns medium = 2^68644 := by
  have e : medium.length * medium.length = 68644 := congrArg (fun k : Nat => k*k) channelCount
  exact congrArg (fun k : Nat => (2:Nat)^k) e

theorem batchCount {A B : Type _} (l : List A) (f : A → List B) (n : Nat)
    (h : ∀ a, (f a).length = n) :
    (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pulseCount (d : Medium) (c : List Particle) :
    (pulse d c).length = c.length + c.length * (c.length * d.length) := by
  unfold pulse
  rw [List.length_append]
  exact congrArg (c.length + ·) (batchCount c _ _ fun _ =>
    batchCount c _ _ fun _ => List.length_map _)

def census : Nat → Nat
  | 0 => 2
  | n+1 => census n + census n * (census n * 262)

theorem countCloud (u v : Rate) (n : Nat) : (cloud medium u v n).length = census n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cloud,pulseCount,ih,channelCount,census]

theorem firstCounts (u v : Rate) :
    (cloud medium u v 1).length = 1050 ∧ (cloud medium u v 2).length = 288856050 := by
  rw [countCloud,countCloud]
  exact ⟨rfl,rfl⟩

end Fusion
