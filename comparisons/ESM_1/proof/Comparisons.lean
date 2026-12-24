import LampsNaming

/-!
A bound on iterations inside the lamp construction.
The two fixed-argument corollaries contain explicit expressibility hypotheses.
-/
namespace Sixteen
open TreeColors Kinetic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def seed : Nat := arrows 10 10 10

theorem seedWire : Built seed 1000100 := by
  apply Built.grow
  · exact ((Built.sim_arrows.ap (Routed.nat 10 _)).ap (Routed.nat 10 _)).ap (Routed.nat 10 _)
  decide

theorem googolWire : Built (10^100 : Nat) 6200 := by
  apply Built.grow
  · exact (Built.power.ap (Routed.nat 10 _)).ap (Routed.nat 100 _)
  decide

theorem iterWire : Built (@repeatOp Nat) 10500 := by
  apply Built.grow
  · exact Live.close (Live.sim_repeatOp (Area.nat.localize (fun _ : Unit => digit 0)))
  decide

theorem wireFits {z b : Nat} (h : Built z b) (p : b ≤ 2^64) :
    A 1 > z := by
  rw [index1]
  exact Nat.lt_of_lt_of_le (Nat.lt_trans Nat.lt_two_pow_self (shortRun h p))
    (charged (by decide : 5 ≤ 64))

theorem iterBound {f : Nat → Nat} {d x r s t : Nat}
    (op : Built f r) (times : Built d s) (arg : Built x t)
    (budget : 10503 + r + s + t ≤ 2^64) :
    A 1 > repeatOp f d x :=
  wireFits (((iterWire.ap op).ap times).ap arg) (by omega)

theorem tenIter {f : Nat → Nat} {r : Nat} (w : Built f r) (hr : r ≤ 2^63) :
    A 1 > repeatOp f 10 seed :=
  iterBound w (Routed.nat 10 _) seedWire (by omega)

theorem sixtyThreeIter {f : Nat → Nat} {r : Nat} (w : Built f r) (hr : r ≤ 2^63) :
    A 1 > repeatOp f 63 (10^100) :=
  iterBound w (Routed.nat 63 _) googolWire (by omega)

def smallBudget (s : Nat) : Prop := 2^(repeatOp mask s s) < pulse 5

theorem manyIter : smallBudget seed :=
  shortRun (((iterWire.ap Built.mask).ap seedWire).ap seedWire) (by decide)

end
end Sixteen

#print axioms Sixteen.iterBound
#print axioms Sixteen.manyIter

