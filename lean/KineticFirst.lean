import KineticReport

/-! A short channel bound implies a strict inequality with the
candidate, whether or not its arithmetical value can be evaluated. -/
namespace Kinetic
noncomputable section

theorem shortRun {z n : Nat} (h : Built z n) (p : n ≤ 2^64) : 2^z < pulse 5 :=
  Nat.lt_of_lt_of_le (Trace.lamp (k:=z) h)
    (later (Nat.le_trans p (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_of_lt energy))))

theorem capacitorWins {z n : Nat} (h : Built z n) (p : n ≤ 2^(2^64)) :
    2^z < capacitor :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Trace.lamp (k:=z) h)
    (later (Nat.le_trans p (Nat.le_of_lt energy))))
    (charged (show 5 ≤ 64 by decide))

theorem startsAbove : 2^TreeColors.entry < capacitor :=
  Nat.lt_of_lt_of_le (shortRun Built.first (by decide)) (charged (by decide))

end
end Kinetic
