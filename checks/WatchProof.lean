import CombinedView

/-!
Replay106.py builds the viewer against the complete proof for this check.
The source of Watch106 is unchanged apart from the import of Standalone
in place of Number106. The latter is the isolated version for daily use.
-/
namespace Dovetail.Watch

theorem projection {p : Job} (v : p.valid) {r : Nat} (c : p.cost < r) :
    decode (output r) p = first p (r-p.cost) := by
  have h := firstSpec p (r-p.cost)
  cases e : first p (r-p.cost) with
  | none =>
    rw [e] at h
    exact (noReport v c).mpr h
  | some t =>
    rw [e] at h
    obtain ⟨_,u,b,d⟩ := h
    have k := delay_spec (p:=p) ⟨_,b⟩
    have a : t ≤ delay p := Nat.le_of_not_gt fun lt => d _ lt k.1
    have eq : delay p = t := Nat.le_antisymm (k.2 _ b) a
    rw [recovered v c (still b u),eq]

theorem projectedBit {p : Job} (v : p.valid) {r : Nat} (c : p.cost < r) :
    (output r).testBit (locate p) = (first p (r-p.cost)).isSome := by
  rw [location v,bitAt v c,← projection v c]
  by_cases h : run p (r-p.cost) = none
  · rw [recovered v c h,h];rfl
  · rw [(noReport v c).mpr h]
    exact Bool.eq_false_iff.mpr (mt Option.isNone_iff_eq_none.mp h)

section tests

def sample := ["111","0L1","1R0","H","0R0"]

#guard parse ("12" :: sample) == some (12, eraser 3)
#guard query 5 (eraser 3) == "Round 5, slot 6990316408, cost 5. No bit yet. The job joins at round 6."
#guard query 11 (eraser 3) == "Round 11, slot 6990316408, cost 5. Bit 0. Still running at step 6."
#guard query 12 (eraser 3) == "Round 12, slot 6990316408, cost 5. Bit 1. First halt at step 7, round 12."
#guard first (eraser 3) (10^100) == some 7
#guard (parse ["1",""]) == some (1,⟨[],[]⟩)
#guard [["1x",""], ["1","10x"], ["5","","H"], ["5","","H","1R1"],
        ["5","","H","1R"], ["5","","H","1X0"], ["5","","H","2L0"]].all
        fun args => (parse args).isNone

end tests

end Dovetail.Watch
#print axioms Dovetail.Watch.projection
#print axioms Dovetail.Watch.projectedBit
