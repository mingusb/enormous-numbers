import DovetailSum
import DovetailTime

namespace TreeColors
open Dovetail Horizon
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry
  Code.width Dovetail.finish Horizon.span distance rush

/-- For any valid machine and data, every finite snapshot past its
admission gives it precisely one slot. Every step is eventually seen. -/
theorem hundredSixthSchedule (r : Nat) :
    (roster r).Nodup ∧ (∀ p : Job, p ∈ roster r ↔ p.valid ∧ p.cost < r) ∧
    round r = (roster r).map fun p => (p,run p (r-p.cost)) :=
  ⟨unique r,fun _ => memRoster,fair r⟩

theorem hundredSixthUniversal {p : Job} (h : p.valid) (t : Nat) (u : 0 < t) :
    (output (p.cost+t)).testBit (locate p) = (run p t).isNone := by
  rw [location h,bitAt h (by omega : p.cost < p.cost + t),Nat.add_sub_cancel_left]

theorem hundredSixthDistinct {p q : Job} (h : p.valid) (k : q.valid)
    (e : locate p = locate q) : p = q := by
  rw [location h,location k] at e
  exact addresses h k e

theorem hundredSixthCount (n) :
    (batch n).length = ((List.range (n+1)).map (jobs n)).sum ∧
    (trace n).length = size n ∧ 2^n ≤ admitted n + 1 :=
  ⟨batchCount n,traceCount n,by rw [← admittedCount];exact rosterBound n⟩

theorem hundredSixthTight {r} (a : Code.width ≤ r) (b : r < finish Code.width) :
    ∃ p : Job, p.valid ∧ p.cost < Code.width ∧ (output r).testBit (address p) = false ∧
      hundredSixthEntry.testBit (address p) = true := by
  unfold hundredSixthEntry
  exact notSooner a b

theorem hundredSixthTime {p : Job} (h : p.valid) (c : p.cost < Code.width) :
    (decode hundredSixthEntry p = none ↔ ¬ Stops p) ∧
      ∀ t, decode hundredSixthEntry p = some t ↔
        run p t = none ∧ ∀ j, run p j = none → t ≤ j := by
  unfold hundredSixthEntry
  exact exactTime h c

theorem hundredSixthAnswer {p : Job} (h : p.valid)
    (c : p.cost ≤ Horizon.span hundredFifthEntry) :
    (hundredSixthEntry.testBit (locate p) = true ↔ Stops p) ∧
    (decode hundredSixthEntry p = none ↔ ¬ Stops p) ∧
      ∀ t, decode hundredSixthEntry p = some t ↔
        run p t = none ∧ ∀ j, run p j = none → t ≤ j := by
  rw [location h]
  exact ⟨hundredSixthDeep h c,hundredSixthTime h (Nat.lt_of_le_of_lt c hundredSixthBudget)⟩

end
end TreeColors
