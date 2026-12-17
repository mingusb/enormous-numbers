import KineticVectors

namespace Kinetic
open Classical
noncomputable section

theorem affordable {z n q} (h : Built z n) (p : n ≤ 2^q) (w : q ≤ 2^64) :
    2^z < capacitor := by
  have le := Nat.le_trans p (Nat.pow_le_pow_right (n:=2) (by decide) w)
  exact capacitorWins h le

theorem fourthCheck : 2^TreeColors.fourthEntry < capacitor :=
  affordable Built.sim_fourthEntry (q:=64) (by decide) (by decide)

end
end Kinetic
