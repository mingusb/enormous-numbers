import BeepName
import CitedMachines
import Duel

namespace Cited
open Dovetail BlogExample BoardTransfer.Frame Classical
open Completion.Protection.Direct.Compact.Certification (rayoBits)
set_option maxHeartbeats 4000000
noncomputable section

-- Section 5.10. An infinite set of exits has no last exit. The last
-- step, including a possible halt, leaves a marked state at time t.
def beepTime (n k : ℕ) : Prop :=
  ∃ M ∈ tables n, ∃ b < n, ∃ t, last (history M) b t ∧ t+1 = k

theorem finiteBeeps (n u : ℕ) :
    BBB n ≤ u ↔ ∀ t, beepTime n t → t ≤ u := by
  rw [bbb_spec]
  constructor
  · rintro h _ ⟨m,ok,b,bn,t,e,rfl⟩
    exact h m ok b bn t e
  · intro h m ok b bn t e
    exact h _ ⟨m,ok,b,bn,t,e,rfl⟩

theorem attained {f : ℕ → Prop} {a : ℕ} (ha : 0 < a)
    (e : ∀ u, a ≤ u ↔ ∀ t, f t → t ≤ u) :
    f a ∧ ∀ t, f t → t ≤ a := by
  have ub := (e a).mp (Nat.le_refl a)
  refine ⟨?_,ub⟩
  by_contra miss
  have h : a ≤ a-1 := by
    apply (e _).mpr
    intro t ht
    have := ub t ht
    have ne : t ≠ a := by rintro rfl; exact miss ht
    omega
  omega

theorem bbbMaximum :
    beepTime 1000 (BBB 1000) ∧ ∀ t, beepTime 1000 t → t ≤ BBB 1000 :=
  attained (Nat.lt_of_le_of_lt (Nat.zero_le _) (BeaverOrder.comparison 956 43 (by decide))) (finiteBeeps 1000)

-- Friedman, FOM 273. BadLen is the first-order predicate in TreeNumber.
-- Require the finite maximum, so no default is assigned to an empty or
-- unbounded set. The existence proof in the paper uses Kruskal's theorem.
def TreeMaximum := ∃ n, TreeNumber.IsTREE3 n
def TREE3 (K : TreeMaximum) : ℕ := Classical.choose K
theorem TREE3_spec (K : TreeMaximum) :
    TreeNumber.BadLen (TREE3 K) ∧ ∀ m, TreeNumber.BadLen m → m ≤ TREE3 K :=
  Classical.choose_spec K

-- The set-coded run lemma. The proof of correspondence
-- is SetCoding.runCoding. Both predicates, the maxima and their uses are formal.
def RunCoding := ∀ k, BeepName.lastTime k ↔ beepTime 1000 k
theorem rayoBeep (encoding : RunCoding) : rayoBits > BBB 1000 := by
  apply BeepName.aboveBeep
  exact ⟨(encoding _).mpr bbbMaximum.1, fun m h => bbbMaximum.2 m ((encoding m).mp h)⟩

end
#print axioms bbbMaximum
#print axioms rayoBeep
end Cited
