import ColorNetworked

/-! Bounded denominators for inserting a rational into every open gap.
Numerators are unrestricted. No reduction to lowest terms is required. -/
namespace TreeColors
noncomputable section
namespace Infill
open Desk

def gap (m a b c d : Nat) :=
  0 < b ∧ b ≤ m ∧ 0 < d ∧ d ≤ m ∧ a*d < b*c

def fits (a b c d u v : Nat) := 0 < v ∧ a*v < b*u ∧ d*u < c*v

def coversAll (m k : Nat) :=
  ∀ a b c d, gap m a b c d → ∃ u v, v ≤ k ∧ fits a b c d u v

def enough (f n k) := ∀ m, Spectrum f n m → coversAll m k
def price (f n) := minimum (enough f n)

variable {m a b c d u v k : Nat}

theorem mediant (p : gap m a b c d) : fits a b c d (a+c) (b+d) := by
  obtain ⟨w,_,_,_,l⟩ := p
  unfold fits
  simp only [Nat.mul_add, Nat.mul_comm b a,Nat.mul_comm b c,Nat.mul_comm d a,
    Nat.mul_comm d c]
  rw [Nat.mul_comm b c] at l
  omega

theorem equalDenom (h : 0 < b) (e : a*b < b*c) :
    fits a b c b (a+a/b+1) (b+1) := by
  have p := Nat.div_add_mod a b
  have q := Nat.mod_lt a h
  rw [Nat.mul_comm b c] at e
  have l := Nat.lt_of_mul_lt_mul_right e
  have g := Nat.mul_le_mul_right (b+1) l
  rw [Nat.mul_succ,Nat.succ_mul,Nat.mul_succ] at g
  unfold fits
  simp only [Nat.mul_succ,Nat.mul_add,Nat.mul_comm b a]
  omega

theorem smallest (h : b*c=a*d+1) (q : fits a b c d u v) :
    b+d ≤ v := by
  obtain ⟨_,p,r⟩ := q
  have i := Nat.mul_le_mul_left d p
  have j := Nat.mul_le_mul_left b r
  have g := congrArg (fun z => z*v) h
  change (b*c)*v=(a*d+1)*v at g
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc] at g
  rw [Nat.mul_succ,Nat.mul_left_comm d a,Nat.mul_left_comm d b] at i
  rw [Nat.mul_succ] at j
  omega

theorem sharp (p : 2 ≤ m) : coversAll m k ↔ 2*m ≤ k+1 := by
  constructor
  · intro h
    have e : gap m 1 m 1 (m-1) := by simp only [gap,Nat.one_mul,Nat.mul_one]; omega
    obtain ⟨u,v,l,r⟩ := h _ _ _ _ e
    have w := smallest (by simp only [Nat.one_mul,Nat.mul_one];omega) r
    omega
  intro h a b c d q
  by_cases w : b=d
  · subst d
    exact ⟨_,_,by have := q.2.1;omega,equalDenom q.1 q.2.2.2.2⟩
  exact ⟨_,_,by unfold gap at q;omega,mediant q⟩

theorem available (f n) : enough f n (price f n) ∧ ∀ k, enough f n k → price f n ≤ k := by
  obtain ⟨z,w⟩ := Desk.bounded f n
  apply minimumSpec
  refine ⟨2*z,?_⟩
  intro m h a b c d l
  have g := w m h
  exact ⟨_,_,by unfold gap at l;omega,mediant l⟩

theorem strict : Summit.Lift price := by
  intro f n h p v d t
  have a : Spectrum f n (v+1+1) := ⟨.seq (.seq p .inc) .inc,
    by simp only [depth];omega,.seq (.seq t .inc) .inc⟩
  have u := (sharp (by omega : 2 ≤ v+1+1)).mp ((available f n).1 _ a)
  omega

end Infill

end
end TreeColors
