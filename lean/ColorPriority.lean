import ColorFractionBound

/-! The first groups of fractions perform a transfer phase. The
remaining groups process powers of the ticket factors, lowest first. -/
namespace TreeColors
noncomputable section
namespace Ratio
open Rewrite

def Reserve (n k r : Nat) :=
  ∀ i, i < slots n → (∀ j, k ≤ j → j ≤ n → i ≠ j+2) → Nat.Coprime (reg n i) r

theorem Reserve.weaken {n k m r} (p : Reserve n k r) (l : m ≤ k) : Reserve n m r :=
  fun i t h => p i t (fun j a => h j (Nat.le_trans l a))

theorem Reserve.put {n k r i} (p : Reserve n k r) (a : k ≤ i) (b : i ≤ n) :
    Reserve n k (ticket n i*r) := by
  intro j l t
  exact (apart l (by unfold slots;omega : i+2 < slots n) (t i a b)).mul_right (p j l t)

theorem Reserve.repeat {n k r} (p : Reserve n k r) (b : k ≤ n) (a) :
    Reserve n k (ticket n k ^ a * r) := by
  induction a with
  | zero => simpa using p
  | succ a ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact ih.put (Nat.le_refl _) b

def Clear (n x : Nat) :=
  (∀ j, j < n → Nat.Coprime (hot n j) x) ∧
    ∀ j, j < n → Nat.Coprime (aux n j) x

def store (n a b r : Nat) := A n ^ a * B n ^ b * r

theorem cleared {n k r} (p : Reserve n k r) (a b : Nat) : Clear n (store n a b r) := by
  constructor <;> intro j t <;> unfold store <;>
    apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros; omega)) <;>
    apply Nat.Coprime.mul_right <;> apply Nat.Coprime.pow_right <;>
    apply apart <;> (try unfold slots) <;> omega

theorem noPush {n x i} (l : i < n) (z : (hot n i).Coprime x) :
    ¬ Eligible x (push n i) := by
  apply miss (d:=hot n i) (big ..) (Nat.dvd_mul_left ..) z
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.mul_right <;> apply apart <;> (try unfold slots) <;> omega
  apply apart <;> (try unfold slots) <;> omega

theorem noLoop {n x i} (l : i < n) (z : (aux n i).Coprime x) :
    ¬ Eligible x (loop n i) := by
  apply miss (d:=aux n i) (big ..) (Nat.dvd_refl _) z
  apply apart <;> (try unfold slots) <;> omega

theorem noQuit {n x i} (l : i < n) (z : (hot n i).Coprime x) :
    ¬ Eligible x (quit n i) := by
  apply miss (d:=hot n i) (big ..) (Nat.dvd_refl _) z
  apply apart <;> (try unfold slots) <;> omega

theorem idle {n x} (e : Clear n x) : next x (engine n) = next x (core n) := by
  rw [engine,reset,endPhase,skip (P:=group n push) (skipAll (fun _ l => noPush l (e.1 _ l))),
    skip (P:=group n loop) (skipAll (fun _ l => noLoop l (e.2 _ l))),
    skip (P:=group n quit) (skipAll (fun _ l => noQuit l (e.1 _ l)))]

theorem pos (n i) : 0 < reg n i := Nat.lt_trans Nat.zero_lt_one (big n i)

theorem pushStep {n i r} (l : i < n) (p : Reserve n i r) (a b) :
    Step (engine n) (hot n i * store n (a+1) b r)
      (aux n i * store n a (b+1) (ticket n i*r)) := by
  apply firesAt (p:=push n) l
  · simp only [push,store,Nat.pow_succ]
    ac_rfl
  · exact Nat.mul_pos (pos ..) (pos ..)
  intro j t d
  apply noPush t
  apply Nat.Coprime.mul_right _ ((cleared p (a+1) b).1 _ t)
  apply apart <;> (try unfold slots) <;> omega

theorem loopStep {n i x} (l : i < n) (p : Clear n x) :
    Step (engine n) (aux n i*x) (hot n i*x) := by
  have e : Skip (aux n i*x) (group n push) := by
    apply skipAll
    intro j t
    apply noPush t
    apply Nat.Coprime.mul_right _ (p.1 _ t)
    apply apart <;> (try unfold slots) <;> omega
  rw [Step,engine,skip e]
  apply firesAt (p:=loop n) l
  · simp only [loop]; ac_rfl
  · exact pos ..
  intro j t d
  apply noLoop t
  apply Nat.Coprime.mul_right _ (p.2 _ t)
  apply apart <;> (try unfold slots) <;> omega

theorem quitStep {n i r} (l : i < n) (p : Reserve n i r) (b) :
    Step (engine n) (hot n i * store n 0 b r) (store n 0 b (ticket n i*r)) := by
  let x := store n 0 b r
  have q := cleared p 0 b
  have a : Skip (hot n i*x) (group n push) := by
    apply skipAll
    intro j t
    apply miss (d:=A n) (big ..) (Nat.dvd_mul_right ..)
    · simp only [x,store,Nat.pow_zero,Nat.one_mul]
      apply Nat.Coprime.mul_right
      · apply apart <;> (try unfold slots) <;> omega
      apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros;omega))
      apply Nat.Coprime.pow_right
      apply apart <;> (try unfold slots) <;> omega
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.mul_right <;> apply apart <;> (try unfold slots) <;> omega
    apply apart <;> (try unfold slots) <;> omega
  have e : Skip (hot n i*x) (group n loop) := by
    apply skipAll
    intro j t
    apply noLoop t
    apply Nat.Coprime.mul_right _ (q.2 _ t)
    apply apart <;> (try unfold slots) <;> omega
  rw [Step,engine,reset,skip a,skip e]
  apply firesAt (p:=quit n) l
  · simp only [quit,x,store]; ac_rfl
  · exact pos ..
  intro j t d
  apply noQuit t
  apply Nat.Coprime.mul_right _ (q.1 _ t)
  apply apart <;> (try unfold slots) <;> omega

end Ratio

end
end TreeColors
