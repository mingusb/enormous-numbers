import ParityWiring

namespace Parity
open Classical
noncomputable section

set_option maxHeartbeats 800000 in
theorem coverage : covers Caucus.fields instruments := by
  refine ((((((counts).sub ?_).sum
    ((fixed).sub ?_)).sum
    ((((((banks Caucus.Form.a Sample.u (fun _ => rfl) t0 ty0 (fun x => t1 (box x))).sub ?_).sum
       ((boost.{0,0} Caucus.Form.a Sample.u (fun _ => rfl) t0 ty0).sub ?_)).sum
       ((boost.{0,1} Caucus.Form.a Sample.u (fun _ => rfl) t1 ty1).sub ?_)).sum
       ((boost.{0,2} Caucus.Form.a Sample.u (fun _ => rfl) t2 ty2).sub ?_)).sum
       ((boost.{0,3} Caucus.Form.a Sample.u (fun _ => rfl) t3 ty3).sub ?_))).sum
    (((((banks Caucus.Form.b Sample.v (fun _ => rfl) t1 ty1 (fun x => t2 (box x))).sub ?_).sum
       ((boost.{1,1} Caucus.Form.b Sample.v (fun _ => rfl) t1 ty1).sub ?_)).sum
       ((boost.{1,2} Caucus.Form.b Sample.v (fun _ => rfl) t2 ty2).sub ?_)).sum
       ((boost.{1,3} Caucus.Form.b Sample.v (fun _ => rfl) t3 ty3).sub ?_))).sum
    ((((banks Caucus.Form.c Sample.w (fun _ => rfl) t2 ty2 (fun x => t3 (box x))).sub ?_).sum
       ((boost.{2,2} Caucus.Form.c Sample.w (fun _ => rfl) t2 ty2).sub ?_)).sum
       ((boost.{2,3} Caucus.Form.c Sample.w (fun _ => rfl) t3 ty3).sub ?_))).sum
    (((banks Caucus.Form.d Sample.z (fun _ => rfl) t3 ty3 t4).sub ?_).sum
       ((boost.{3,3} Caucus.Form.d Sample.z (fun _ => rfl) t3 ty3).sub ?_))
  all_goals
    intro x h
    unfold instruments
    repeat' first | exact h | exact List.mem_append_right _ h | apply List.mem_append_left

end
end Parity
