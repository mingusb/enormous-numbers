import ColorKinds

namespace TreeColors
noncomputable section
namespace Levels
open Relative Summit Desk

/-- Slot zero keeps the input oracle available at a fixed small address. -/
def gather (V : Source) (F : Nat → Operator) : Source :=
  fun U f => cap (fun
    | 0 => f
    | k+1 => F k (V U f))

theorem gatherPort (V F) : Port (gather V F) 2 := by
  intro U f x
  change cap _ (x*2*2) = f x
  unfold cap
  rw [OwnCode.evenRow,show x*2=OwnCode.slot 0 x by rfl,OwnCode.readWeave]

theorem growsGather (V F) : expands (gather V F) :=
  Port.sufficient (gatherPort V F) (by decide)

theorem component (V F U f k) :
    Strict (F k (V U f)) (gather V F U f) := by
  unfold gather
  exact upper _ (k+1)

def source91 := gather source90 TypesUp.stage
theorem expands91 : expands source91 := growsGather _ _

theorem allKinds91 (U f k) :
    Strict (TypesUp.stage k (source90 U f)) (source91 U f) :=
  component _ _ _ _ k

theorem noCeiling91 (U f k j) :
    Strict (TypesUp.lower k (fun y => repeatOp (TypesUp.seed k) j y) (source90 U f))
      (source91 U f) :=
  (TypesUp.higherIterations k j _).trans (allKinds91 U f (k+1))

theorem above90 (U f) : Strict (source90 U f) (source91 U f) :=
  (Scripts.includes Relative.full _).trans (allKinds91 U f 0)

end Levels

end
end TreeColors
