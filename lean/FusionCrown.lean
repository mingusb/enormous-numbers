import FusionDescentLaws

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
def launches (u : Jump) : Tower :=
  ⟨fun | 0 => (Tree.tip : Tree) | d+1 => start u d⟩

def starts (u : Jump) (a : Tower) :=
  root a = Tree.tip ∧
  (∀ x, root (slide a x) = u (root x)) ∧
  ∀ d f x, agree d (slide (slide a f) x) (spread (successive d f x))

theorem nextLaunch (u : Jump) (d : Nat) (f x : Tower) :
    agree d (slide (slide (launches u) f) x) (spread (successive d f x)) := by
  change fan d (orbit d (f.val (d+1)) (x.val d)) =
    fan d (fun i => (successive d f x i).val d)
  exact congrArg (fan d) (funext fun i => (successiveAt _ _ _ i).symm)

theorem startsRule (u : Jump) (a : Tower) : starts u a ↔ a = launches u := by
  constructor
  · rintro ⟨r,h,t⟩
    apply columnEq.mpr
    intro k
    match k with
    | 0 => exact r
    | 1 =>
      funext x
      obtain ⟨v,rfl⟩ := anyCell a 0 x
      exact h v
    | d+2 =>
      funext f x
      obtain ⟨v,rfl⟩ := anyCell a (d+1) f
      obtain ⟨w,rfl⟩ := anyCell a d x
      exact (t d v w).trans (nextLaunch u d v w).symm
  rintro rfl
  exact ⟨rfl,fun _ => rfl,nextLaunch u⟩

def cascadeAt (x : Tower) (z : Tower → Tree) : Nat → Tower → Tree
  | 0, v => z v
  | k+1, v => cascadeAt x z k (slide v x)

theorem toBottom (x : Tower) : cascadeAt x root = down x := by
  funext k v
  induction k generalizing v with
  | zero => rfl
  | succ k ih => exact ih (slide v x)

def useSeries (u : Jump) (x : Tree) :=
  cascadeAt (launches u) (fun v => root (slide v (seeded x)))

theorem seriesAt (u : Jump) (x : Tree) (d : Nat) (v : Tower) :
    useSeries u x d v = useAt u x (d+1) (v.val (d+1)) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih => exact ih (slide v (launches u))

theorem seriesLevel (u : Jump) (x : Tree) (d : Nat) :
    useSeries u x d (launches u) = level u x d :=
  seriesAt u x d (launches u)

end
end Fusion.Bridge
