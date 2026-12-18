import CanopyScale

/-! Logical relation at *all* finite types. A numerical operation is a
lower bound on a tree operation if it takes related inputs to related
outputs. Strictness at level zero pays for the diagonal selection. -/

namespace Canopy.Witness
open TreeColors
noncomputable section

def realizes (b : Scale) (n : Nat) : (d : Nat) → Tier d → Index d → Prop
  | 0, t, x => Nat.le 2 x ∧ Nat.lt x (run b t n)
  | d+1, f, g => ∀ t x, realizes b n d t x → realizes b n d (f t) (g x)

variable {b : Scale} {n d : Nat} {t : Tier d} {x : Index d}
  {f : Tier (d+1)} {g : Index (d+1)}

theorem keepFirst (w : Growing b) (s : Nat → Tier d)
    (h : realizes b n d (s 0) x) : realizes b n d (fan d s) x := by
  induction d with
  | zero =>
    rw [realizes] at h ⊢
    exact ⟨h.1,Nat.lt_trans h.2 (inside w s (Nat.zero_le n))⟩
  | succ d ih =>
    rw [realizes] at h ⊢
    intro t v q
    exact ih (fun i => s i t) (h t v q)

theorem selectOne (w : Growing b) (s : Nat → Tier d) (a : Nat → Index d)
    (h : ∀ i, realizes b n d (s i) (a i)) :
    realizes b n d (fan d s) (select d a) := by
  induction d with
  | zero =>
    have p (i) : Nat.le 2 (a i) ∧ Nat.lt (a i) (run b (s i) n) := h i
    have e := funded w s (i:=a 0) (p 0).2
    exact ⟨(p (a 0)).1,Nat.lt_trans (p (a 0)).2 (Nat.lt_trans Nat.lt_two_pow_self e)⟩
  | succ d ih =>
    rw [realizes]
    intro t v q
    refine ih (fun i => s i t) (fun i => a i v) ?_
    intro i
    have z := h i
    rw [realizes] at z
    exact z _ _ q

theorem marchStep (w : Growing b) (a : realizes b n (d+1) f g)
    (h : realizes b n d t x) (j) :
    realizes b n d (march d f t j) (g x) := by
  rw [realizes] at a
  cases j with
  | tip => exact a _ _ h
  | fork s =>
    exact a _ _ (keepFirst w (ahead t (fun i => march d f t (s i))) h)

theorem sequence (w : Growing b) (a : realizes b n (d+1) f g)
    (h : realizes b n d t x) (i : Nat) :
    realizes b n d (orbit d f t i) (repeatOp (α:=Index d) g (i+1) x) := by
  induction i with
  | zero =>
    rw [realizes] at a
    exact a _ _ h
  | succ i ih => exact marchStep w a ih _

theorem jumped (w : Growing b) (n d) : realizes b n (d+2) (raise d) (jump d) := by
  rw [realizes]
  intro f g a
  rw [realizes]
  intro t x h
  exact selectOne w (orbit d f t) (fun i => repeatOp (α:=Index d) g (i+1) x)
    (sequence w a h)

end
end Canopy.Witness
