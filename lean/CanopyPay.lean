import CanopyWalk

namespace Canopy
noncomputable section

structure Growing (f : Scale) : Prop where
  tall : ∀ n, n < f n
  order : ∀ {i j}, i ≤ j → f i ≤ f j

variable {g : Nat → Scale} {a b i j m n : Nat}

theorem first (u : ∀ i, Growing (g i)) (n i) :
    batch g n i < batch g n (i+1) :=
  (u i).tall _

theorem more (u : ∀ i, Growing (g i)) (n) (h : i ≤ j) :
    batch g n i ≤ batch g n j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ step => exact Nat.le_trans step (Nat.le_of_lt (first u _ _))

theorem starts (u : ∀ i, Growing (g i)) (n i) : n ≤ batch g n i :=
  more u n (Nat.zero_le _)

theorem follows (u : ∀ i, Growing (g i)) (h : m ≤ n) (i) :
    batch g m i ≤ batch g n i := by
  induction i with
  | zero => exact h
  | succ i ih => exact (u i).order ih

theorem earns (u : ∀ i, Growing (g i)) (h : i < g 0 n) :
    2 ^ (g i n) < visit g n := by
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  apply Nat.lt_succ_of_le
  exact Nat.le_trans ((u i).order (starts u n i)) (more u n (i:=i+1) h)

theorem visits (u : ∀ i, Growing (g i)) : Growing (visit g) where
  tall n := Nat.lt_trans ((u 0).tall n) (Nat.lt_trans Nat.lt_two_pow_self
    (earns u (Nat.lt_of_le_of_lt (Nat.zero_le n) ((u 0).tall n))))
  order h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ
    (Nat.le_trans (follows u h _) (more u _ ((u 0).order h))))

variable {b₀ : Scale}

theorem runs (b : Growing b₀) (t) : Growing (run b₀ t) := by
  induction t with
  | tip => exact b
  | fork _ ih => exact visits ih

theorem funded (b : Growing b₀) (t : Nat → Tree) (h : i < run b₀ (t 0) n) :
    2 ^ run b₀ (t i) n < run b₀ (.fork t) n :=
  earns (g:=fun j => run b₀ (t j)) (fun j => runs b (t j)) h

theorem across (b : Growing b₀) (t : Nat → Tree) (h : i ≤ n) :
    2 ^ run b₀ (t i) n < run b₀ (.fork t) n :=
  funded b t (Nat.lt_of_le_of_lt h ((runs b _).tall _))

theorem inside (b : Growing b₀) (t : Nat → Tree) (h : i ≤ n) :
    run b₀ (t i) n < run b₀ (.fork t) n :=
  Nat.lt_trans Nat.lt_two_pow_self (across b t h)

end
end Canopy
