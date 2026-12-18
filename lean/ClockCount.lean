import ClockBasis

/-!
An independent check of the first layer and all later layer sizes.
Nothing here evaluates a network signal or uses the earlier records.
-/

namespace ReturnLaw.Clock

private theorem blockLength {α β : Type _} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem crossLength (gs : List Gate.{16}) (xs : List Signal.{16}) :
    (cross gs xs).length = gs.length * xs.length^4 := by
  unfold cross
  refine blockLength gs _ _ ?_
  intro g
  rw [show xs.length^4 = xs.length * (xs.length * (xs.length * xs.length)) by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]]
  refine blockLength xs _ _ ?_
  intro a
  refine blockLength xs _ _ ?_
  intro b
  refine blockLength xs _ _ ?_
  intro c
  exact List.length_map _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem paletteCounts :
    basics.length = 59 ∧ singles.flatten.length = 489 ∧
    doubles.flatten.flatten.length = 3332 ∧
    palette.seeds.length = 3880 ∧ palette.gates.length = 768 := by
  decide +kernel

def wireCount : Nat → Nat
  | 0 => 3881
  | k+1 => wireCount k + 769 * (wireCount k)^4

theorem numberOfWalks (k : Nat) : (lengths palette k).length = wireCount k := by
  unfold lengths
  rw [List.length_map]
  obtain ⟨_,_,_,s,g⟩ := paletteCounts
  induction k with
  | zero =>
    rw [network,List.length_cons,s,wireCount]
  | succ k ih =>
    rw [network, List.length_append, crossLength, ih, List.length_cons, g, wireCount]

theorem oneLayer : (lengths palette 1).length = 174462025678253130 := by
  rw [numberOfWalks]
  decide +kernel

end ReturnLaw.Clock
