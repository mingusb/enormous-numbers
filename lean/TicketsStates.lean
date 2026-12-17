import TicketsPacks

namespace Tickets
open Classical
noncomputable section

theorem reject {n} : ¬ readable n [n] := fun z => Nat.lt_irrefl _ (z.2 n List.mem_cons_self)

theorem dead {n u v} (a : ¬readable n u) (b : ¬readable n v) :
    same (readable n) u v := fun _ =>
  iff_of_false (fun e => a (concatenate.mp e).1) (fun e => b (concatenate.mp e).1)

theorem enumeration (n) : representatives (readable n) ([n]::choices n) := by
  constructor
  · intro u
    by_cases h : readable n u
    · obtain ⟨v,g,e⟩ := complete n u
      refine ⟨v,List.mem_cons_of_mem _ g,(equivalent h (sound g)).mpr ?_⟩
      intro i
      rw [e]
      exact ⟨fun x => ⟨h.2 i x,x⟩,And.right⟩
    exact ⟨_,List.mem_cons_self,dead h reject⟩
  rw [List.pairwise_cons]
  exact ⟨fun _ m h => reject ((status h).mpr (sound m)),
    (different n).imp_of_mem fun a b v t => v ((equivalent (sound a) (sound b)).mp t)⟩

theorem exactStates (n : Nat) : memory n = 2^n + 1 := by
  rw [minimum (enumeration n),List.length_cons,count]

end
end Tickets
