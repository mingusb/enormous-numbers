import LocksColumns

namespace Locks
open Classical
noncomputable section

open Distances (Column ink0 ink1 ink2 ink3 ink4)
variable {p : Column}

theorem constant {x y} (u : linked x y) (v : fixed y ∈ base) :
    legible (fun _ => x) := ⟨_,fun _ => u,(pure v row).raise (by decide)⟩

theorem stock (q : p ∈ Distances.standards) : legible p := by
  simp [Distances.standards] at q
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,fun _ => linked.low _,(computes.self row).left.raise (by decide)⟩
  · exact ⟨_,fun _ => linked.low _,(succ (computes.self row).left).raise (by decide)⟩
  · exact constant (.low (put (0 : Nat))) (by simp [base,natural])
  · exact constant (.low (put True)) (by simp [base])
  · exact constant (.low (put true)) (by simp [base])
  · exact constant (.low (put ())) (by simp [base])
  · exact constant (.mid (put Nat)) (by simp [base])
  · exact constant (.mid (put Prop)) (by simp [base])
  · exact constant (.mid (put Bool)) (by simp [base])
  · exact constant (.mid (put Unit)) (by simp [base])
  · exact constant (.high (put Type)) (by simp [base])
  · exact constant (.high (put Val.{0})) (by simp [base])
  · exact constant (.top (put (Type 1))) (by simp [base])
  · exact constant (.top (put Val.{1})) (by simp [base])
  · exact constant (links (.sky (Type 2))) (by simp [key,base])
  · exact constant (links (.sky Val.{2})) (by simp [key,base])

theorem allColumns (q : p ∈ Distances.columns) : legible p := by
  simp only [Distances.columns,List.mem_append] at q
  rcases q with q|v
  case inr => exact (tray2.promote tray3 link23 v).read
  rcases q with q|v
  case inr => exact (tray1.promote tray3 link13 v).read
  rcases q with q|v
  case inr => exact (tray1.promote tray2 link12 v).read
  rcases q with q|v
  case inr => exact (tray0.promote tray3 link03 v).read
  rcases q with q|v
  case inr => exact (tray0.promote tray2 link02 v).read
  rcases q with q|v
  case inr => exact (tray0.promote tray1 link01 v).read
  rcases q with q|v
  case inr =>
    exact tray3.spaces (fun t => .literal 4 (put t)) (fun _ => .full _)
      (show arc third (fun t => Object.literal 4 (put t)) ∈ base from by simp [base]) v
  rcases q with q|v
  case inr =>
    exact tray2.spaces (fun t => third (put t)) (fun _ => .top _)
      (show arc second (fun t => third (put t)) ∈ base from by simp [base]) v
  rcases q with q|v
  case inr =>
    exact tray1.spaces (fun t => second (put t)) (fun _ => .high _)
      (show arc first (fun t => second (put t)) ∈ base from by simp [base]) v
  rcases q with q|v
  case inr =>
    exact tray0.spaces (fun t => first (put t)) (fun _ => .mid _)
      (show arc ground (fun t => first (put t)) ∈ base from by simp [base]) v
  rcases q with (((h|h)|h)|h)|h
  · exact stock h
  · exact (tray0.points h).read
  · exact (tray1.points h).read
  · exact (tray2.points h).read
  exact (tray3.points h).read

end
end Locks
