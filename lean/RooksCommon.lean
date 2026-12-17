import RooksFixed

namespace Rooks
open Classical
noncomputable section


open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {n : Nat} {a b : Jack}

theorem firstOK (u : price a ≤ n) (v : price b ≤ n) :
    works (Harmonics.first a b) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (price a) (price b) + 12 ≤ _
    omega
  · change price a ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later (item.left r (chart h a) (chart h b)) (by omega)

theorem secondOK (u : price a ≤ n) (v : price b ≤ n) :
    works (Harmonics.second a b) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (price a) (price b) + 12 ≤ _
    omega
  · change price b ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later (item.right r (chart h a) (chart h b)) (by omega)

theorem plugOK (u : price a ≤ n) (v : price b ≤ n) :
    works (Harmonics.plug a b) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (max (price a) (price b)+12) (price a) + 12 ≤ _
    omega
  · change price b ≤ _
    omega
  intro I e Y x h r
  have l := item.left r (label.map inUpper (chart h a) (chart h b)) (chart h a)
  have t := item.right r (label.map inUpper (chart h a) (chart h b)) (chart h a)
  exact calcAt.later (item.apply inUpper l t (chart h b)) (by omega)

theorem dirOK (u : price a ≤ n+12) : works (Harmonics.direct a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change price a ≤ _
    omega
  · change price a ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later r (Nat.zero_le _)

theorem eraseOK (u : price a ≤ n) : works (Harmonics.erase a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change price a ≤ _
    omega
  · change 12 ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later (highUnitValue e) (by omega)

theorem equalOK (u : price a ≤ n) : works (Harmonics.equal a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (price a) (price a) + 12 ≤ _
    omega
  · change 12 ≤ _
    omega
  intro I e Y x h r
  have l := item.left r (chart h a) (chart h a)
  have t := item.right r (chart h a) (chart h a)
  exact calcAt.later (item.test inUpper l t).toFlag (by omega)

theorem clearOK (u : price a ≤ n) : works (Harmonics.clear a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change 12 ≤ _
    omega
  · change price a + 12 ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later (label.empty inUpper (chart h a)) (by omega)

theorem leadOK (u : price a ≤ n) : works (Harmonics.lead a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (price a) (price a+12) + 12 ≤ _
    omega
  · change price a + 12 ≤ _
    omega
  intro I e Y x h r
  have l := item.left r (chart h a) (label.list inUpper (chart h a))
  have t := item.right r (chart h a) (label.list inUpper (chart h a))
  exact calcAt.later (item.cons inUpper l t) (by omega)

end
end Rooks
