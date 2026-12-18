import CanopyReturn
import CanopyPower

namespace Canopy
noncomputable section

variable {b : Scale} {m n i k : Nat} {t : Tree}

theorem elevatedGuide (w : Growing b) (g u x n) :
    2 ^ run b (u x) n < run b (explore g u x) n := by
  cases g with
  | tip => exact crown_above w u x n
  | fork q =>
    let h : Jump := fun x => .fork (ahead (crown u x)
      (fun i => explore (q i) (crown u) x))
    have a : run b (crown u x) n < run b (h x) n :=
      inside w (ahead (crown u x) (fun i => explore (q i) (crown u) x)) (Nat.zero_le n)
    exact Nat.lt_trans (crown_above w u x n)
      (Nat.lt_trans a (Nat.lt_trans Nat.lt_two_pow_self (crown_above w h x n)))

theorem boundary (w : Growing b) (t n) :
    run b (crown (reflect b) t) n < run b (excursion b t) n := by
  let g := crown (reflect b) t
  exact Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans (mirror w g n)
    (Nat.lt_trans Nat.lt_two_pow_self (elevatedGuide w g (reflect b) g n)))

theorem through (w : Growing b) (t n) :
    run b (reflect b t) n < run b (excursion b t) n :=
  Nat.lt_trans Nat.lt_two_pow_self
    (Nat.lt_trans (crown_above w (reflect b) t n) (boundary w t n))

theorem pass (w : Growing b) (t n) :
    run b t n < run b (excursion b t) n :=
  Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans (mirror w t n) (through w t n))

theorem visited (w : Growing b) (h : i < b n) :
    2 ^ run b (stage b i) n < run b (atlas b) n :=
  funded w (stage b) h

theorem centre (w : Growing b) (n) :
    run b (atlas b) n < run b (core b) n :=
  Nat.lt_trans (pass w (atlas b) n)
    (Nat.lt_trans Nat.lt_two_pow_self (elevatedGuide w (atlas b) (excursion b) (atlas b) n))

theorem complete (w : Growing b) (h : i < b n) :
    2 ^ run b (stage b i) n < finish b n :=
  Nat.lt_trans (visited w h) (Nat.lt_trans (centre w n)
    (Nat.lt_trans Nat.lt_two_pow_self (mirror w (core b) n)))

theorem horizon (w : Growing b) (i) : ∀ n ≥ i, 2 ^ run b (stage b i) n < finish b n :=
  fun _ a => complete w (Nat.lt_of_le_of_lt a (w.tall _))

theorem outside (w : Growing b) (q) : ¬computes (run b (core b)) q (finish b) :=
  escape w (core b) q

theorem repeatRace (w : Growing b) (h : 2^512 ≤ b n) (k) :
    tower (run b (stage b k) n + 3) (b n) < run b (stage b (k+1)) n :=
  Nat.lt_trans (selfRace w (Nat.le_trans h (atLeast w _ _))) (through w (stage b k) n)

def leap (x : Nat) := tower x 1

def leaps (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => leap (leaps x k)

theorem more_height (h : i ≤ k) (x) : tower i x ≤ tower k x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

theorem through_stages (w : Growing b) (h : 2^512 ≤ b n)
    (a : m ≤ b n) (k) : leaps m k ≤ run b (stage b k) n := by
  induction k with
  | zero => exact a
  | succ k ih =>
    apply Nat.le_trans _ (Nat.le_of_lt (repeatRace w h k))
    exact Nat.le_trans (more_height (Nat.le_trans ih (Nat.le_add_right _ _)) 1)
      (tower_order _ (Nat.lt_of_le_of_lt (Nat.zero_le n) (w.tall n)))

theorem diagonal (w : Growing b) (h : 2^512 ≤ b n)
    (a : m < b n) : leaps m m < finish b n :=
  Nat.lt_of_le_of_lt (through_stages w h (Nat.le_of_lt a) m)
    (Nat.lt_trans Nat.lt_two_pow_self (complete w a))

end
end Canopy
