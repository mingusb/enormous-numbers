import TicketsAcross

namespace Tickets
open Classical
noncomputable section

open Bindery (Spin)
theorem written (i) : write (Bindery.file i) = numeral i := leaf _ _

theorem assigned : observed Bindery.scales := by
  unfold Bindery.scales
  refine .both (.both (models.sufficient ?_ (Bindery.file 0))
      (models.sufficient ?_ (Bindery.file 0,Bindery.file 0))) (models.sufficient ?_ (0,0))
  · refine ⟨fun t => read t.l,fun z => ⟨{blank with l:=write z},readWrite z⟩,?_⟩
    intro f u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [id_eq,writeRead]
      exact single (early.left List.mem_cons_self)
    all_goals
      apply single
      apply early.right
      apply List.mem_map.mpr
      refine ⟨_,?_,rfl⟩
    all_goals
      simp only [fixed,Bindery.file,Bindery.spot0,Bindery.spot1,Bindery.spot2,Bindery.spot3,Bindery.top,leaf]
      repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · refine ⟨fun t => (read t.l,read t.r),?_,?_⟩
    · rintro ⟨x,y⟩
      exact ⟨{blank with l:=write x,r:=write y},by simp⟩
    intro f u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl
    · simp only [writeRead]
      exact single (early.left List.mem_cons_self)
    · simp only [writeRead]
      exact single (early.left (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [writeJoin,writeRead]
    exact keep (combine (early.left List.mem_cons_self)
      (early.left (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨fun t => (t.m,t.n),?_,?_⟩
  · rintro ⟨x,y⟩
    exact ⟨{blank with m:=x,n:=y},rfl⟩
  intro f u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [written]
    apply single
    apply early.left
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

end
end Tickets
