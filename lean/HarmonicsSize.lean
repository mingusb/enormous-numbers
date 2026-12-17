import HarmonicsCases

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}

set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed TreeColors.ninetyThirdEntry FlatTables.maximum

theorem Gate.thirdSize (e : Desk I) :
    Gate (F:=Clock) e (fun _ _ => TreeColors.ninetyThirdEntry) 1374 := by
  let d := Form.num
  have g := Gate.q_maximum (e.with d)
  apply Gate.grow
  · exact d.solve (g.ap (d.here e)) (fun _ _ _ => FlatTables.decides _)
  decide

end
end Harmonics
