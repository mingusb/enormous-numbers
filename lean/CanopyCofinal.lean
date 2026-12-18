import CanopyReduction

namespace Canopy.Witness
noncomputable section

variable {b g : Scale} {n d x : Nat} {u : Jump} {t : Tree}

theorem lift0 {p r : Tree} {i : Nat} (z : realizes b n 0 p i)
    (e : run b p n < run b r n) : realizes b n 0 r i :=
  ⟨z.1,Nat.lt_trans z.2 e⟩

theorem available (w : Growing b) (h : realizes b n 1 u g)
    (d : Nat) : realizes b n (d+1) (start u d) (base g d) := by
  cases d with
  | zero => exact h
  | succ j => exact jumped w n j

theorem evaluate (w : Growing b) (h : realizes b n 1 u g) (e : realizes b n 0 t x)
    {d} {p : Tier d} {q : Index d} (a : realizes b n d p q) :
    realizes b n 0 (useAt u t d p) (result g x d q) := by
  induction d with
  | zero => exact a
  | succ d ih =>
    rw [realizes] at a
    cases d with
    | zero => exact a _ _ e
    | succ k => exact ih (a _ _ (available w h k))

theorem levels (w : Growing b) (h : realizes b n 1 u g)
    (e : realizes b n 0 t x) (d : Nat) :
    realizes b n 0 (level u t d) (row g x d) :=
  evaluate w h e (available w h d)

theorem cap (w : Growing b) (h : realizes b n 1 u g) :
    realizes b n 1 (crown u) (diagonalAt g) := by
  intro t x e
  exact selectOne w (d:=0) (level u t) (row g x) (levels w h e)

theorem underGuide (w : Growing b) (h : realizes b n 1 u g) (t : Tree) :
    realizes b n 1 (explore t u) (diagonalAt g) := by
  cases t with
  | tip => exact cap w h
  | fork s =>
    let v := fun x => Tree.fork (ahead (crown u x)
      (fun i => explore (s i) (crown u) x))
    have a : realizes b n 1 v g := by
      intro p i a
      have c := lift0 (h _ _ a)
        (Nat.lt_trans Nat.lt_two_pow_self (crown_above w u p n))
      exact keepFirst w (d:=0)
        (ahead (crown u p) (fun j => explore (s j) (crown u) p)) c
    exact cap w a

theorem root (w : Growing b) (l : port (advance giant)+1 ≤ n) :
    realizes b n 1 (reflect b) K := by
  intro t x a
  change Nat.le 2 x ∧ Nat.lt x (run b t n) at a
  exact ⟨Nat.le_trans a.1 (Nat.le_of_lt (K_inflates a.1)),
    Nat.lt_of_le_of_lt (K_mono a.1 (Nat.le_of_lt a.2)) (reflectedK w t l)⟩

end
end Canopy.Witness
