import ColorGrowthWord

namespace TreeColors
open Classical
noncomputable section
namespace PrefixOrder
open Query Machine Scan

abbrev Map := Tape → Tape
def ones (x : Tape) : Rate
  | 0 => 0
  | i+1 => ones x i + (x i).toNat
def move (n : Nat) (b : Box) : Map := fun x i =>
  if ∃ m, Eval b.p b.e n 0 0 m ∧ Eval b.q b.d m (i+1) (ones x i) 0
  then !x i else x i
def fixes (f : Map) (k : Nat) := ∀ x, repeatOp f k x = x
def order (f : Map) (k : Nat) :=
  0 < k ∧ fixes f k ∧ ∀ t, 0 < t → fixes f t → k ≤ t
def candidate (n k) := ∃ b, Size n b ∧ order (move n b) k
def largest (n) := peak (candidate n)
end PrefixOrder

def sixtyThirdEntry := PrefixOrder.largest sixtySecondEntry

namespace PrefixOrder
open Query Machine Scan

def sameBefore (i : Nat) (x y : Tape) := ∀ j, j < i → x j = y j
def rooted (f : Map) :=
  ∀ i x y, sameBefore i x y → (f x i = f y i ↔ x i = y i)

theorem amount {i x y} (h : sameBefore i x y) : ones x i = ones y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ones,ones,h i (by omega),ih (fun j e => h j (by omega))]

theorem normal (n b) : rooted (move n b) := by
  intro i x y h
  unfold move
  rw [amount h]
  split <;> simp

variable {f : Map}

theorem square (h : rooted f) : rooted (f ∘ f) := by
  intro i x y p
  have e : sameBefore i (f x) (f y) :=
    fun j l => (h j x y (fun t u => p t (by omega))).mpr (p j l)
  exact (h i _ _ e).trans (h i _ _ p)

theorem twice (f : Map) (k : Nat) (x) :
    repeatOp f (2*k) x = repeatOp (f ∘ f) k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,repeatOp,repeatOp,ih];rfl

theorem odd {t} (h : rooted f) (a : fixes f (2*t+1)) : fixes f 1 := by
  intro x
  change f x = x
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have s (k) : sameBefore i (repeatOp f k x) x := by
      induction k with
      | zero => exact fun _ _ => rfl
      | succ k u =>
        intro j l
        exact ((h j _ _ (fun r p => u r (by omega))).mpr (u j l)).trans (ih j l)
    have e (k) : repeatOp f (2*k) x i = x i := by
      induction k with
      | zero => rfl
      | succ k u =>
        rw [Nat.mul_succ,repeatOp,repeatOp]
        have z := (h i _ _ (s (2*k))).mpr u
        have p := h i _ _ (s (2*k+1))
        rw [repeatOp,z] at p
        revert p
        cases f (f (repeatOp f (2*k) x)) i <;> cases f x i <;> cases x i <;> simp
    exact (((h i _ _ (s (2*t))).mpr (e t)).symm).trans (congrFun (a x) i)

theorem halves {k} (h : order f (2*k)) : order (f ∘ f) k := by
  refine ⟨by have := h.1;omega,fun x => (twice f k x).symm.trans (h.2.1 x),?_⟩
  intro t p a
  have := h.2.2 _ (show 0 < 2*t by omega) (fun x => (twice f t x).trans (a x))
  omega

theorem power {k} (h : rooted f) (v : order f k) : ∃ j : Nat, k = 2^j := by
  induction k using Nat.strongRecOn generalizing f with
  | ind k ih =>
    have p := v.1
    by_cases a : k = 2*(k/2)
    · obtain ⟨j,e⟩ := ih (k/2) (by omega) (square h) (halves (a ▸ v : order f (2*(k/2))))
      exact ⟨j+1,by rw [Nat.pow_succ,←e];omega⟩
    have z := v.2.1
    rw [show k = 2*(k/2)+1 by omega] at z
    have q := v.2.2 1 (by decide) (odd h z)
    exact ⟨0,by rw [Nat.pow_zero];omega⟩

theorem bounded (n) : ∃ m, ∀ k, candidate n k → k ≤ m := by
  let boxes := (pool n).flatMap (fun p => (pool n).flatMap (fun e =>
    (pool n).flatMap (fun q => (pool n).map (Box.mk p e q))))
  obtain ⟨m,a⟩ := boundOn boxes (fun g => order (move n g)) (by
    intro g j k u v
    exact Nat.le_antisymm (u.2.2 _ v.1 v.2.1) (v.2.2 _ u.1 u.2.1))
  refine ⟨m,?_⟩
  rintro k ⟨b,⟨x,y⟩,z⟩
  exact a b (List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩) k z

end PrefixOrder

end
end TreeColors
