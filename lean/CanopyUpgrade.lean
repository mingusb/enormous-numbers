import CanopyRoutes

/-! On a route of length k, the descent and the return each give
k upgrades. The terminal vertex gives one more. The transformation
being iterated is the diagonal over *all* finite types. -/

namespace Canopy.Witness
open TreeColors (repeatOp)
noncomputable section

def upgrades (f : Scale) (k : Nat) := repeatOp diagonalAt (2*k+1) f

theorem shift (n : Nat) (g : Scale) :
    repeatOp diagonalAt (n+1) g = repeatOp diagonalAt n (diagonalAt g) := by
  induction n with
  | zero => rfl
  | succ n a =>
    change diagonalAt (repeatOp diagonalAt (n+1) g) = diagonalAt _
    rw [a]

theorem double (g k) : upgrades g (k+1) = diagonalAt (upgrades (diagonalAt g) k) := by
  unfold upgrades
  rw [show 2*(k+1)+1 = (2*k+1+1)+1 by omega]
  change diagonalAt (repeatOp diagonalAt (2*k+1+1) g) = _
  rw [shift]

variable {b g : Scale} {n k x : Nat} {u : Jump} {t : Tree}

theorem fare (w : Growing b) (u : Jump) (t n) :
    n+1 < run b (crown u t) n :=
  Nat.lt_of_le_of_lt ((runs w (u t)).tall n)
    (Nat.lt_trans Nat.lt_two_pow_self (crown_above w u t n))

theorem returnTrip (w : Growing b) (a : route n t k) (h : realizes b n 1 u g) :
    realizes b n 1 (explore t u) (upgrades g k) := by
  induction a generalizing u g with
  | stay t => exact underGuide w h t
  | @follow s i k d _ ih =>
    let f : Jump := fun p => .fork (ahead (crown u p)
      (fun j => explore (s j) (crown u) p))
    have v : realizes b n 1 f (upgrades (diagonalAt g) k) := by
      intro p x u₀
      have e := ih (cap w h) p x u₀
      have l := Nat.lt_of_le_of_lt (Nat.succ_le_succ d) (fare w u p n)
      have c := funded w (ahead (crown u p)
        (fun j => explore (s j) (crown u) p)) (i:=i+1) l
      exact lift0 e (Nat.lt_trans Nat.lt_two_pow_self c)
    rw [double]
    exact cap w v

def H (x : Nat) := upgrades K (K x) (diagonalAt K x)

theorem Hbound (w : Growing b) (l : port (advance giant)+1 ≤ n) :
    realizes b n 1 (excursion b) H := by
  intro t x h
  have e := root w l
  exact returnTrip w (guided l h) e _ _ (cap w e _ _ h)

end
end Canopy.Witness
