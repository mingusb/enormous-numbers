import Number105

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

namespace Fusion.Examples
open Classical

theorem atom_inj {A : Type 8} {a b : A} (e : Dot.point a = Dot.point b) : a = b := by
  cases e
  rfl

theorem rate_inj {f g : Rate} (h : fixed f = fixed g) : f = g := by
  funext i
  exact congrArg ULift.down (congrFun (atom_inj h) (ULift.up i))

theorem emits {a : Particle} (e : fixed f₁ = a []) (x : Nat) :
    amount a x = f₁ x := by
  have q : ∃ f, fixed f = a [] := ⟨f₁,e⟩
  rw [amount,dite_eq_left q,rate_inj ((choose_spec q).trans e.symm)]

/-- At zero pulses, both parents contribute, even if they coincide. -/
theorem noPulse (d : Medium) (u v : Rate) :
    joint d u v 0 = 2^(1 + (u 0 + v 0)) := by
  simp only [joint,yieldAt,cloud,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,emits (a:=one (fixed u)) (f₁:=u) rfl,
    emits (a:=one (fixed v)) (f₁:=v) rfl,Nat.add_zero]

theorem singleSplit (d : Medium) : population d 1 0 = 8 := by
  rw [population]
  change joint d (population d 0) (population d 0) 0 + 0 = _
  rw [noPulse,population]

theorem twoSplits (d : Medium) : population d 2 0 = 2048 := by
  rw [population]
  change joint d (population d 0) (population d 1) 0 +
    (joint d (population d 1) (population d 0) 0 + 0) = _
  rw [noPulse,noPulse,singleSplit,population]

/-- This is the innermost call, with the unmodified 262-channel medium. -/
example : population medium 0 0 = 1 := by rw [population]
example : population medium 1 0 = 8 := singleSplit _
example : population medium 2 0 = 2048 := twoSplits _

end Fusion.Examples
