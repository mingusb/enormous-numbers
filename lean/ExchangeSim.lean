import ExchangeZone

namespace Exchanges
open Classical
noncomputable section

open Parity (Port Point parallel shadow pool ring)
attribute [local irreducible] rounds lenses checks Parity.depth

theorem closed {n} {F : Parity.Family} (w : ∀ f, F f → valid n f) {p} (a : ring F p) : valid n p := by
  induction a with
  | one => exact fun _ _ _ _ _ => Iff.rfl
  | atom v => exact w _ v
  | add _ _ u v =>
    intro e t x y h
    simp only [u e t x y h,v e t x y h]
  | mul _ _ u v =>
    intro e t x y h
    exact and_congr (u e t x y h) (v e t x y h)

theorem carry {n p} (a : valid n p) {l v} {e : Layout} (u : faithful e)
    {x y} (h : hue (n+18) x = hue (n+18) y) :
    shadow l v p (showAt e x) → shadow l v p (showAt e y) := by
  rintro ⟨z,q,b⟩
  obtain ⟨t,d,k⟩ := follow (routes e l v)
    (earlier h (Nat.add_le_add_left (lengthRoutes e l v) n)) (permitted q)
  exact ⟨_,back u d,(a e u _ _ k).mp (by rw [located u];exact b)⟩

theorem translation {n p} (a : pool n p) : valid (18*n) p := by
  induction n generalizing p with
  | zero => exact closed (fun _ h => test h) a
  | succ n ih =>
    change ring (fun p => ∃ a b f, pool n f ∧ p = shadow a b f) p at a
    rw [Nat.mul_succ]
    apply closed _ a
    rintro _ ⟨_,_,_,v,rfl⟩
    exact fun _ u _ _ h => ⟨carry (ih v) u h,carry (ih v) u h.symm⟩

/-- An office has room to keep the test address while inspecting
a different address on every slot of a seventeen-port layout. -/
def front (p : Port) : Slot := ⟨p.val,by omega⟩
def rear (p : Port) : Slot := ⟨p.val+1,by omega⟩

theorem frontOk : faithful front := by
  intro i j h
  exact Fin.ext (congrArg (fun t : Slot => t.val) h)

theorem rearOk : faithful rear := by
  intro i j h
  exact Fin.ext (Nat.succ.inj (congrArg (fun t : Slot => t.val) h))

set_option exponentiation.threshold 262144 in
theorem allowance : 18 * Parity.depth + 18 ≤ rounds := by
  have fit (m d : Nat) (w : m + 6 ≤ d) : 18 * 2^m + 18 ≤ 2^d := by
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) w
    rw [Nat.pow_add] at v
    have b : 0 < 2^m := Nat.pow_pos (by decide)
    omega
  delta rounds Parity.depth
  exact fit (2^17) (2^18) (by decide)

end
end Exchanges
