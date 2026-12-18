import FusionAssemblies
import CanopyVictory

/-! This is the first module to import record 104. Everything through
FusionAssemblies belongs to the independent construction or to general
facts about it. We now supply witnesses for the growth comparison. -/

namespace Fusion.Bridge
open Classical Canopy
noncomputable section

abbrev Branch := Shape (Bin Unit) (Bin Empty) (Bin Empty) (Bin Unit)

def toBranch : Tree → Branch :=
  Tree.rec (motive := fun _ => Branch) (.atom (put ()))
    (fun _ g => .spray (put ()) g)

def ofBranch : Branch → Tree :=
  Shape.rec (motive := fun _ => Tree) (fun _ => .tip)
    (fun a _ _ => Empty.elim (get Empty a))
    (fun a _ _ _ _ => Empty.elim (get Empty a))
    (fun _ _ f => .fork f)

theorem to_of_branch (x) : toBranch (ofBranch x) = x := by
  induction x with
  | atom a => cases a; rfl
  | pendant a => exact (get Empty a).elim
  | bridge a => exact (get Empty a).elim
  | spray a f ih =>
    change Shape.spray (put ()) (fun i => toBranch (ofBranch (f i))) = _
    cases a
    exact congrArg _ (funext ih)

theorem of_to_branch (x) : ofBranch (toBranch x) = x := by
  induction x with
  | tip => rfl
  | fork f ih => exact congrArg Tree.fork (funext ih)

instance : Vessel Tree where
  carrier := Branch
  put := toBranch
  get := ofBranch
  back := of_to_branch
  forth := to_of_branch

theorem guide : Presented (labels Unit Empty Empty Unit) 3 :=
  Domain.unit.four Domain.nil Domain.nil Domain.unit
theorem tree : Domain Tree 4 := guide.domain in2_6 rfl

theorem tip : Source Tree.tip 6 := by
  have t : Source (fun _ : Unit => Tree.tip) 4 :=
    guide.extract in2_7 (by
      apply congrArg (@Dot.point (Bin Unit → Branch))
      funext a
      cases a
      rfl)
  exact (t.ap (supplied in2_2) tree).weaken (by decide)

theorem fork : Source Tree.fork 8 := by
  have a : Source (fun _ : Unit => Tree.fork) 4 := by
    refine guide.extract in2_10 ?_
    apply congrArg (@Dot.point (Bin Unit → (Ground Nat → Branch) → Branch))
    funext y g
    cases y
    change Shape.spray (put ()) (fun i => g (.up i)) =
      Shape.spray (put ()) (fun i => toBranch (ofBranch (g (.up i))))
    exact congrArg _ (funext fun _ => (to_of_branch _).symm)
  exact (a.ap (supplied in2_2) ((Domain.num.fn tree).fn tree)).weaken (by decide)

end
end Fusion.Bridge
