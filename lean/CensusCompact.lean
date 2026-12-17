import CensusSample

/-! Compactness of the binary product, specialized to a Boolean observation.
A locally constant observation has one uniform bound on its support. -/
namespace Census
open Classical
noncomputable section

theorem agrees.trim {n k x y} (h : agrees n x y) (w : k ≤ n) : agrees k x y :=
  fun i b => h i (Nat.lt_of_lt_of_le b w)

def uniformOn (p : Test) (n : Nat) (x : Tape) :=
  ∃ k, ∀ y z, agrees n x y → agrees k y z → (p y ↔ p z)
def put (x : Tape) (n : Nat) (a : Bool) : Tape :=
  fun j => if j = n then a else x j

theorem putKeeps (x n a) : agrees n x (put x n a) := by
  intro i b
  exact (ite_eq_right (Nat.ne_of_lt b)).symm

theorem fork {n x p} (h : ∀ a, uniformOn p (n+1) (put x n a)) : uniformOn p n x := by
  obtain ⟨s,l⟩ := h false
  obtain ⟨t,r⟩ := h true
  refine ⟨s+t,fun y z u v => ?_⟩
  have w : agrees (n+1) (put x n (y n)) y := by
    intro i a
    unfold put
    split
    · subst i; rfl
    exact u _ (by omega)
  cases e : y n with
  | false => rw [e] at w; exact l _ _ w (v.trim (Nat.le_add_right _ _))
  | true => rw [e] at w; exact r _ _ w (v.trim (Nat.le_add_left _ _))

def path (p : Test) : Nat → Tape
  | 0 => fun _ => false
  | n+1 => put (path p n) n (if uniformOn p (n+1) (put (path p n) n false) then true else false)

theorem persist {p n} (h : uniformOn p n (path p n)) : uniformOn p 0 (path p 0) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    rw [path] at h
    split at h
    · rename_i a
      exact fork (fun b => by cases b <;> assumption)
    exact False.elim (by contradiction)

theorem kept (p) {i n} (l : i < n) : path p n i = path p (i+1) i := by
  induction l with
  | refl => rfl
  | @step n h ih =>
    rw [path]
    exact ((putKeeps (path p n) n _ i h).symm).trans ih

theorem compact {p} (h : localTest p) : ∃ k, ∀ y z, agrees k y z → (p y ↔ p z) := by
  let w := fun i => path p (i+1) i
  obtain ⟨n,t⟩ := h w
  have a : uniformOn p n (path p n) := by
    refine ⟨n,fun y z b c => ?_⟩
    have d : agrees n w y := fun i l => (kept p l).symm.trans (b i l)
    exact (t y d).symm.trans (t z (fun i l => (d i l).trans (c i l)))
  obtain ⟨k,q⟩ := persist a
  exact ⟨k,fun y z l => q y z (fun _ e => False.elim (Nat.not_lt_zero _ e)) l⟩

end
end Census
