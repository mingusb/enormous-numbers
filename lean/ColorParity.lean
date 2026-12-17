import ColorThreshold

namespace TreeColors
noncomputable section
namespace Threshold
open Query

def parity (x : Tape) (i : Nat) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => parity x (i+1) (b ^^ x i) k

theorem past (x : Tape) (j i : Nat) (a b : Bool) (k : Nat) (m : j < i) :
    parity (write j a x) i b k = parity x i b k := by
  induction k generalizing i b with
  | zero => rfl
  | succ k ih =>
    rw [parity,parity,show write j a x i = x i from ite_eq_right (by omega)]
    exact ih _ _ (by omega)

theorem invert (x : Tape) (i : Nat) (b : Bool) (k) :
    parity x i (!b) k = !(parity x i b k) := by
  induction k generalizing i b with
  | zero => rfl
  | succ k ih =>
    rw [parity,parity,show ((!b) ^^ x i) = !(b ^^ x i) by cases b <;> cases x i <;> rfl,ih]

theorem opposite {a b : Int} {v} (g : sign v a) (h : sign (!v) b) :
    a ≠ b ∧ sign v (a-b) := by
  cases v <;> simp [sign] at * <;> omega

theorem necessary (i k d) (b : Bool)
    (e : Realizes (fun x => parity x i b k) d) : k ≤ d := by
  induction k generalizing i d b with
  | zero => omega
  | succ k ih =>
    obtain ⟨p,q,r⟩ := e
    have sep (x : Tape) :
        p (write i false x) ≠ p (write i true x) ∧ sign (parity x (i+1) b k) (delta i p x) := by
      have u := r (write i false x)
      have v := r (write i true x)
      dsimp only at u v
      rw [parity,past x i (i+1) false _ k (by omega),show write i false x i = false by simp [write],
        Bool.xor_false] at u
      rw [parity,past x i (i+1) true _ k (by omega),show write i true x i = true by simp [write],
        Bool.xor_true,invert] at v
      exact opposite u v
    have a : d ≠ 0 := fun h => (sep Blank).1 (q.flat h _ _)
    have := ih (i+1) (d-1) b ⟨_,q.drop i,fun x => (sep x).2⟩
    omega

theorem exactParity (i k) (b : Bool) :
    Realizes (fun x => parity x i b k) k := by
  induction k generalizing i b with
  | zero => exact ⟨_,.const (value b),fun x => by cases b <;> simp [sign,value,parity]⟩
  | succ k ih =>
    obtain ⟨f,p,r⟩ := ih (i+1) b
    refine ⟨_,.plus p.step (.times i (.plus p.neg p.neg)),?_⟩
    intro x
    have e := r x
    dsimp only at e ⊢
    rw [parity]
    cases a : x i with
    | false => simpa [gate,a] using e
    | true =>
      simp only [Bool.xor_true,invert,gate,a,ite_true]
      cases y : parity x (i+1) b k <;> rw [y] at e <;> simp [sign] at * <;> omega

end Threshold

end
end TreeColors
