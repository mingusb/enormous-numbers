import CanopyElevation

/-! Recursion on a guide tree. Every vertex rebuilds the entire
hierarchy of finite types. Each outgoing branch receives that
hierarchy as its starting rule. A later excursion uses the outcome
of the previous excursion to build its guide. -/

namespace Canopy
noncomputable section

def explore : Tree → Jump → Jump :=
  Tree.rec (motive := fun _ => Jump → Jump) crown
    (fun _ go u =>
      let v := crown u
      crown (fun x => .fork (ahead (v x) (fun i => go i v x))))

def excursion (b : Scale) (t : Tree) : Tree :=
  let guide := crown (reflect b) t
  explore guide (reflect b) guide

def stage (b : Scale) : Nat → Tree
  | 0 => .tip
  | n+1 => excursion b (stage b n)

def atlas (b : Scale) := Tree.fork (stage b)

def core (b : Scale) :=
  explore (atlas b) (excursion b) (atlas b)

def finish (b : Scale) := run b (reflect b (core b))

end
end Canopy
