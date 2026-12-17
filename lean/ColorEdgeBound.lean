import ColorRotor

namespace TreeColors
open Classical
noncomputable section
namespace Boundary

abbrev Family := List Bool → Prop
def cut (b : Bool) (S : Family) : Family := fun w => S (b::w)
def both (S : Family) : Family := fun w => cut false S w ∧ cut true S w
def vol : Nat → Family → Nat
  | 0,S => if S [] then 1 else 0
  | d+1,S => vol d (cut false S) + vol d (cut true S)
def edges : Nat → Family → Nat
  | 0,_ => 0
  | d+1,S => edges d (cut false S) + edges d (cut true S) + 2*vol d (both S)
def survives (m k) := ∃ S, vol (m+m) S = k ∧ 0 < k ∧ m*k ≤ edges (m+m) S
def needed (m) := minimum (survives m)
def cost (n) := needed (Beacons.start n)
end Boundary

def sixtyFourthEntry := Boundary.cost sixtyThirdEntry

namespace Boundary

def estimate (v e : Nat) := v = 0 ∧ e = 0 ∨ ∃ r : Nat, e + 2^r ≤ (r+1)*v

theorem ordered {p q x y a b z : Nat} (l : p ≤ q)
    (u : a + 2^p ≤ (p+1)*x) (v : b + 2^q ≤ (q+1)*y)
    (c : z ≤ x) (d : z ≤ y) :
    ∃ r : Nat, a+b+2*z+2^r ≤ (r+1)*(x+y) := by
  rcases Nat.lt_or_eq_of_le l with g|g
  · by_cases f : p+2 ≤ q
    · refine ⟨q,?_⟩
      have m := Nat.mul_le_mul_right x (Nat.succ_le_succ f)
      change (p+2+1)*x ≤ (q+1)*x at m
      rw [show p+2+1 = (p+1)+2 by omega,Nat.add_mul] at m
      rw [Nat.mul_add]
      rw [Nat.add_right_comm a b, Nat.add_assoc (a+2*z)]
      exact Nat.add_le_add (Nat.le_trans (Nat.add_le_add (Nat.le_of_add_right_le u)
        (Nat.mul_le_mul_left 2 c)) m) v
    obtain rfl : q = p+1 := by omega
    by_cases h : z ≤ 2^p
    · refine ⟨p+1,?_⟩
      rw [Nat.mul_add,Nat.succ_mul (p+1) x]
      omega
    refine ⟨p+1+1,?_⟩
    rw [Nat.pow_succ 2 (p+1),Nat.pow_succ,Nat.succ_mul (p+1+1) (x+y),Nat.mul_add,Nat.succ_mul (p+1) x]
    rw [Nat.pow_succ] at v
    omega
  subst q
  refine ⟨p+1,?_⟩
  rw [Nat.pow_succ,Nat.succ_mul (p+1) (x+y),Nat.mul_add]
  omega

theorem merge {x y a b z} (u : estimate x a) (v : estimate y b)
    (c : z ≤ x) (d : z ≤ y) : estimate (x+y) (a+b+2*z) := by
  rcases u with ⟨rfl,rfl⟩|⟨p,u⟩
  · simpa [Nat.eq_zero_of_le_zero c] using v
  rcases v with ⟨rfl,rfl⟩|⟨q,v⟩
  · simpa [Nat.eq_zero_of_le_zero d] using (show estimate x a from .inr ⟨_,u⟩)
  right
  rcases Nat.le_total p q with h|h
  · exact ordered h u v c d
  rw [Nat.add_comm a b,Nat.add_comm x y]
  exact ordered h v u d c

theorem monotone {S T : Family} (d) (p : ∀ w, S w → T w) : vol d S ≤ vol d T := by
  induction d generalizing S T with
  | zero =>
    by_cases q : S []
    · simp [vol,q,p _ q]
    simp [vol,q]
  | succ d ih =>
    rw [vol,vol]
    exact Nat.add_le_add (ih (fun w => p (false::w))) (ih (fun w => p (true::w)))

theorem boundary (d S) : estimate (vol d S) (edges d S) := by
  induction d generalizing S with
  | zero =>
    by_cases q : S []
    · right; exact ⟨0,by simp [edges,vol,q]⟩
    left; simp [edges,vol,q]
  | succ d ih =>
    rw [vol,edges]
    exact merge (ih _) (ih _) (monotone _ (fun _ h => h.1)) (monotone _ (fun _ h => h.2))

theorem lowerBound {e x m} (a : estimate x e) (h : 0 < x) (q : m*x ≤ e) : 2^m ≤ x := by
  rcases a with ⟨rfl,_⟩|⟨p,a⟩
  · omega
  have b : 0 < 2^p := Nat.pow_pos (by decide)
  have s : m ≤ p := by
    by_cases w : m ≤ p
    · exact w
    have := Nat.mul_le_mul_right x (show p+1 ≤ m by omega)
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le s
  rw [Nat.pow_add, Nat.add_assoc,Nat.add_mul] at a
  have u := Nat.mul_le_mul_right x (show t+1 ≤ 2^t from Nat.lt_two_pow_self)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n:=t))
  rw [Nat.mul_comm x]
  omega

theorem price {m k} (h : survives m k) : 2^m ≤ k := by
  obtain ⟨s,rfl,x,p⟩ := h
  exact lowerBound (boundary _ s) x p

end Boundary

end
end TreeColors
