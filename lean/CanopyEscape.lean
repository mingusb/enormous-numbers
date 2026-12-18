import CanopyRace

/-! The key uniformity is that the tree construction does not
change when a new test is chosen. A single tree wins every race,
starting at a threshold determined entirely by the wiring. -/

namespace Canopy
open Classical
noncomputable section

def computes (u : Scale) (q : Net) (v : Scale) :=
  ∀ n i, accepts u q n i ↔ i = v n

variable {b f : Scale} {n i j : Nat} {q : Net} {t : Tree}

theorem correct (h : computes (run b t) q f) (n) :
    firstHit (run b t) q n (f n) :=
  ⟨(h n _).mpr rfl,fun i u v => Nat.ne_of_lt u ((h n i).mp v)⟩

theorem uniformly (w : Growing b) (a : computes (run b t) q f)
    (h : port (advance q)+1 ≤ n) :
    tower (f n+3) (b n) < run b (reflect b t) n :=
  race w t (correct a _) (Nat.lt_of_le_of_lt h ((runs w t).tall n)) (Nat.le_refl _)

theorem tower_high (i j : Nat) : i ≤ tower i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i h => exact Nat.lt_of_le_of_lt h Nat.lt_two_pow_self

theorem escape (w : Growing b) (t q) : ¬computes (run b t) q (run b (reflect b t)) := by
  intro h
  have v := uniformly w h (Nat.le_refl _)
  have a := Nat.lt_of_le_of_lt (tower_high _ _) v
  omega

theorem own : computes (run b t) (.probe 0 1) (run b t) := fun _ _ => eq_comm

set_option exponentiation.threshold 512 in
theorem charged : port (advance (.probe 0 1))+1 < 2^512 := by decide

theorem selfRace (w : Growing b) (h : 2^512 ≤ run b t n) :
    tower (run b t n+3) (b n) < run b (reflect b t) n :=
  race w t (correct own n) (Nat.lt_of_lt_of_le charged h) (Nat.le_refl _)

end
end Canopy
