import TicketsDigits

namespace Tickets
open Classical
noncomputable section

open Bindery (Spin)
universe u
variable {k : Valuation → Digits.{u}} {a b : Payload.{u} → Spin} {t : Type u → Spin}

theorem data (q : onto k) (h : supplies k a t b) :
    observed (Bindery.readings a t b) := by
  unfold Bindery.readings
  refine .both (.both (models.sufficient ?_ (splice k blank))
    (models.sufficient ?_ ((k blank).first,(k blank).second)))
    (models.sufficient ?_ ((k blank).x,(k blank).y))
  · refine ⟨splice k,q.row,?_⟩
    intro f m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      dsimp only [splice]
      first | apply triple | apply join | apply single
    all_goals
      apply h
      repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · refine ⟨_,q.types,?_⟩
    intro f m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      dsimp only
      first | apply join | apply single
    all_goals
      apply h
      repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · refine ⟨_,q.pair,?_⟩
    intro f m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    all_goals
      dsimp only
      first | apply join | apply single
    all_goals
      apply h
      repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

end
end Tickets
