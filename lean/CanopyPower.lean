import CanopyLevels

/-! Every stage of the progression, including its recursive marches,
really increases the result. These statements quantify over all
finite types, all test inputs and every possible guiding tree. -/

namespace Canopy
noncomputable section

def above (b : Scale) (d : Nat) (x y : Tier d) :=
  ∀ v z n, 2 ^ run b (useAt v z d x) n < run b (useAt v z d y) n

def strong (b : Scale) : (d : Nat) → Tier d → Prop
  | 0, _ => True
  | d+1, f => ∀ x, strong b d x → strong b d (f x) ∧ above b d x (f x)

variable {b : Scale} {d : Nat} {x y z : Tier d} {f : Tier (d+1)}

theorem combine (a : above b d x y) (c : above b d y z) : above b d x z :=
  fun v t n => Nat.lt_trans (a v t n) (Nat.lt_trans Nat.lt_two_pow_self (c v t n))

theorem branch0 (w : Growing b) (d) (g : Nat → Tier d) :
    above b d (g 0) (fan d g) := by
  intro v t n
  rw [pointwise]
  exact across w (fun i => useAt v t d (g i)) (Nat.zero_le n)

theorem sustaining (w : Growing b) (d) (g : Nat → Tier d)
    (h : strong b d (g 0)) : strong b d (fan d g) := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [strong] at h ⊢
    intro x a
    have u := h x a
    exact ⟨ih (fun i => g i x) u.1,combine u.2 (branch0 w d (fun i => g i x))⟩

theorem march_gain (w : Growing b) (a : strong b (d+1) f)
    (h : strong b d x) (t) :
    strong b d (march d f x t) ∧ above b d x (march d f x t) := by
  rw [strong] at a
  cases t with
  | tip => exact a _ h
  | fork g =>
    let p := ahead x (fun i => march d f x (g i))
    obtain ⟨s,q⟩ := a _ (sustaining w d p h)
    exact ⟨s,combine (branch0 w d p) q⟩

theorem orbit_strong (w : Growing b) (a : strong b (d+1) f)
    (h : strong b d x) (i) : strong b d (orbit d f x i) := by
  induction i with
  | zero => rw [strong] at a; exact (a _ h).1
  | succ i ih => exact (march_gain w a ih _).1

theorem orbit_gain (w : Growing b) (a : strong b (d+1) f)
    (h : strong b d x) (i) : above b d (orbit d f x i) (orbit d f x (i+1)) :=
  (march_gain w a (orbit_strong w a h i) _).2

theorem raised (w : Growing b) (d) : strong b (d+2) (raise d) := by
  rw [strong]
  intro f a
  constructor
  · rw [strong]
    intro x h
    have u := a
    rw [strong] at u
    exact ⟨sustaining w d (orbit d f x) (u _ h).1,
      combine (u _ h).2 (branch0 w d (orbit d f x))⟩
  intro v t n
  cases d with
  | zero => exact across w (orbit 0 f t) (Nat.zero_le n)
  | succ k => exact branch0 w _ (orbit _ f (start v k)) v t n

theorem powers (w : Growing b) (d) : strong b (d+1) (start (reflect b) d) := by
  cases d with
  | zero =>
    rw [strong]
    exact fun x _ => ⟨True.intro,fun _ _ n => mirror w x n⟩
  | succ d => exact raised w d

end
end Canopy
