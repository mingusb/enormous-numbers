import ColorOdometer

namespace TreeColors
noncomputable section
namespace Dial
open Suite Query

def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | t+1 => ((pair t).2, (pair t).1 + (pair t).2)

def invisible (n d : Nat) :=
  ∀ f, Allowed n f → ∀ x : Nat, f (x+d).testBit = f x.testBit
def reset (n t : Nat) :=
  0 < t ∧ invisible n (pair t).1 ∧ invisible n ((pair t).2 - 1)
def wait (n : Nat) := minimum (reset n)

end Dial

def fortySeventhEntry := Dial.wait fortySixthEntry

namespace Dial
open Suite Query

theorem packed (k) (a : Tape) : ∃ x : Nat, Agree k a x.testBit := by
  induction k generalizing a with
  | zero => exact ⟨0,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ k ih =>
    obtain ⟨x,h⟩ := ih (fun i => a (i+1))
    refine ⟨2*x+(a 0).toNat,?_⟩
    rintro (_|i) p
    · rw [Nat.testBit_zero]
      cases a 0 <;> simp <;> omega
    rw [Nat.testBit_succ,show (2*x+(a 0).toNat)/2=x by cases a 0 <;> simp <;> omega]
    exact h i (by omega)

theorem equalMod {k x y : Nat} : Agree k x.testBit y.testBit ↔ x%2^k = y%2^k := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases e : i < k
    · rw [h _ e]
    simp [e]
  intro h i e
  have v := congrArg (fun a : Nat => a.testBit i) h
  simpa [Nat.testBit_mod_two_pow,e] using v

theorem quiet {n d} (h : 2^horizon n ∣ d) : invisible n d := by
  obtain ⟨u,rfl⟩ := h
  intro f e x
  exact universal n _ e _ _ (equalMod.mpr (Nat.add_mul_mod_self_left ..))

theorem times {n d} (h : invisible n d) (k) : invisible n (d*k) := by
  induction k with
  | zero => simp [invisible]
  | succ k ih =>
    intro f p x
    rw [Nat.mul_succ,← Nat.add_assoc,h f p,ih f p]

theorem half {k d : Nat} (v : ¬2^(k+1) ∣ d) :
    ∃ a b, d*a = 2^k + 2^(k+1)*b := by
  induction k with
  | zero =>
    exact ⟨1,d/2,by simp only [Nat.pow_zero,Nat.mul_one] at *;omega⟩
  | succ k ih =>
    by_cases h : 2^(k+1) ∣ d
    · obtain ⟨a,rfl⟩ := h
      have e : ¬2 ∣ a := by
        intro t
        apply v
        rw [Nat.pow_succ]
        exact Nat.mul_dvd_mul_left _ t
      refine ⟨1,a/2,?_⟩
      rw [Nat.mul_one, Nat.pow_succ _ (k+1)]
      conv => lhs; rhs; rw [show a = 1+2*(a/2) by omega]
      grind
    obtain ⟨a,b,s⟩ := ih h
    exact ⟨a*2,b,by rw [← Nat.mul_assoc,s,Nat.pow_succ _ (k+1),Nat.pow_succ _ k];grind⟩

theorem smaller {n k} (u : EnoughBits n (k+1)) (p : invisible n (2^k)) : EnoughBits n k := by
  intro f h x y t
  obtain ⟨a,w⟩ := packed (k+1) x
  obtain ⟨b,v⟩ := packed (k+1) y
  rw [u _ h _ _ w,u _ h _ _ v]
  have r : a%2^k = b%2^k := equalMod.mp (fun i l =>
    (w i (by omega)).symm.trans ((t i l).trans (v i (by omega))))
  have fromRes (z : Nat) : f z.testBit = f (z%2^k).testBit := by
    have e := times p (z/2^k) _ h (z%2^k)
    rwa [Nat.mod_add_div] at e
  exact (fromRes a).trans (r ▸ (fromRes b).symm)

theorem silence (n d) : invisible n d ↔ 2^horizon n ∣ d := by
  refine ⟨fun h => ?_,quiet⟩
  cases e : horizon n with
  | zero => simp
  | succ k =>
    apply Classical.byContradiction
    intro v
    obtain ⟨a,b,g⟩ := half v
    have w := times h a
    rw [g] at w
    have z : invisible n (2^(k+1)*b) := quiet (by rw [e];exact Nat.dvd_mul_right _ _)
    have p : invisible n (2^k) := by
      intro f t x
      have s := w _ t x
      rwa [← Nat.add_assoc,z _ t] at s
    have q := smaller (n:=n) (e ▸ universal n) p
    have l : horizon n ≤ k := (minimumSpec (P:=EnoughBits n) ⟨_,q⟩).2 _ q
    omega

end Dial

end
end TreeColors
