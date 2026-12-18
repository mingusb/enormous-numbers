import ClockCapCode

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

abbrev HasClock (n : Nat) (h : Nat) := Known.{16,1} palette n h

variable {m n h i j : Nat}

theorem callNat {f : Nat → Nat} (p : Known.{16,1} palette f i)
    (a : HasClock n j) : HasClock (f n) (max i j + 1) :=
  makeApp.{16,1,1,_} (X:=fun _ => Nat) (Y:=fun _ _ => Nat) (m:=max i j)
    (f:=fun _ => f) (x:=fun _ => n) app1_1
    ((l0_15.up (Nat.zero_le _)).use id) ((l0_15.up (Nat.zero_le _)).use _)
    ((p.up (Nat.le_max_left _ _)).use id) ((a.up (Nat.le_max_right _ _)).use id)

theorem numeral (x : Nat) : HasClock x x := by
  induction x with
  | zero => exact l0_25
  | succ x ih =>
    have w := callNat l0_28 ih
    rwa [Nat.max_comm, Nat.max_eq_left (Nat.zero_le _)] at w

theorem numberFn : Known.{16,2} palette (Nat → Nat) 1 :=
  makeSort.{16,1,1,_} (X:=fun _ => Nat) (Y:=fun _ _ => Nat)
    pi1_1 (l0_15.use id) (l0_15.use _)

theorem callTwo {f : Nat → Nat → Nat} (p : Known.{16,1} palette f h)
    (a : HasClock m i) (b : HasClock n j) :
    HasClock (f m n) (max h (max i j)+3) := by
  let k := max h (max i j)
  have x : Known.{16,1} palette (f m) (k+1+1) :=
    makeApp.{16,1,1,_} (X:=fun _ => Nat) (Y:=fun _ _ => Nat → Nat) (m:=k+1)
      (f:=fun _ => f) (x:=fun _ => m) app1_1
      ((l0_15.up (Nat.zero_le _)).use id) ((numberFn.up (by omega)).use _)
      ((p.up (by unfold k; omega)).use id) ((a.up (by unfold k; omega)).use id)
  exact (callNat x b).up (by unfold k; omega)

theorem clockSum (a : HasClock m i) (b : HasClock n j) :
    HasClock (m+n) (max i j + 3) := by
  have v := callTwo l0_30 a b
  rw [Nat.max_eq_right (Nat.zero_le _)] at v
  exact v

theorem clockMul (a : HasClock m i) (b : HasClock n j) :
    HasClock (m*n) (max i j + 3) := by
  have v := callTwo l0_31 a b
  rw [Nat.max_eq_right (Nat.zero_le _)] at v
  exact v

theorem clockPow (a : HasClock m i) (b : HasClock n j) :
    HasClock (m^n) (max i j + 3) := by
  have v := callTwo l0_35 a b
  rw [Nat.max_eq_right (Nat.zero_le _)] at v
  exact v

theorem clockTwo (a : HasClock n j) : HasClock (2^n) (j+3) := by
  have v := clockPow l0_27 a
  rwa [Nat.max_eq_right (Nat.zero_le _)] at v

end
end ReturnLaw.Transfer
