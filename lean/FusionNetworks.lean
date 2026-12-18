import FusionTraces

namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem two : Domain Two 2 := Domain.num.prod Domain.num
theorem three : Domain Three 3 := Domain.num.prod two
theorem four : Domain Four 4 := Domain.num.prod three
theorem bare : Domain Bare 8 := three.sum (four.sum (two.sum (three.sum (three.sum two))))
theorem unary : Domain Unary 5 := two.sum four

theorem panel : Presented (labels Bare Unary Unit Empty) 10 :=
  bare.four unary Domain.unit Domain.nil

theorem net : Domain Net 11 := panel.domain in2_6 rfl

theorem simpleReady : Source simple 11 := by
  refine panel.extract in2_7 ?_
  apply congrArg (@Dot.point (Bin Bare → Trace))
  funext a
  exact ((simpleTo _).trans (congrArg Shape.atom (put_forth a))).symm

theorem wrapReady : Source wrap 11 := by
  refine panel.extract in2_8 ?_
  apply congrArg (@Dot.point (Bin Unary → Trace → Trace))
  funext a p
  change Shape.pendant a p = toTrace (wrap (get Unary a) (ofTrace p))
  rw [wrapTo,put_forth,trace_round]

theorem deny : Source Net.deny 15 := by
  have d : Source (fun _ : Unit => Net.deny) 11 := by
    refine panel.extract in2_9 ?_
    apply congrArg (@Dot.point (Bin Unit → Trace → Trace → Trace))
    funext a p q
    cases a
    change Shape.bridge _ p q =
        Shape.bridge (put ()) (toTrace (ofTrace p)) (toTrace (ofTrace q))
    rw [trace_round,trace_round]
    rfl
  exact (d.ap (supplied in2_2) (net.fn (net.fn net))).weaken (by decide)

end
end Fusion.Bridge
