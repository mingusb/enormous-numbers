import LocksNative

namespace Locks
open Classical
noncomputable section

open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

variable {s : Size.{u}} {t : Size.{max u v}}

def crossed (s : Size.{u}) (t : Size.{max u v}) :=
  ∀ ⦃r⦄, r ∈ shift.{u,v} (fun x => key (s.showAt x)) (fun A => key (s.name A))
    (fun x => key (t.showAt x)) (fun A => key (t.name A)) → made r 0

theorem link01 : crossed.{0,1} Rooks.small Rooks.middle := by
  intro r h
  change r ∈ shift.{0,1} ground (fun A => first (put A)) first (fun A => second (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link02 : crossed.{0,2} Rooks.small Rooks.large := by
  intro r h
  change r ∈ shift.{0,2} ground (fun A => first (put A)) second (fun A => third (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link03 : crossed.{0,3} Rooks.small Rooks.upper := by
  intro r h
  change r ∈ shift.{0,3} ground (fun A => first (put A)) third fourth at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link12 : crossed.{1,2} Rooks.middle Rooks.large := by
  intro r h
  change r ∈ shift.{1,2} first (fun A => second (put A)) second (fun A => third (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link13 : crossed.{1,3} Rooks.middle Rooks.upper := by
  intro r h
  change r ∈ shift.{1,3} first (fun A => second (put A)) third fourth at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link23 : crossed.{2,3} Rooks.large Rooks.upper := by
  intro r h
  change r ∈ shift.{2,3} second (fun A => third (put A)) third fourth at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,or_true]

theorem raised {p} (u : crossed.{u,v} s t) (h : p ∈ Rooks.lifts.{u,v} s t) : expresses p := by
  simp [Rooks.lifts] at h
  rcases h with rfl|rfl
  · exact viaArc s.name (fun A => t.name (ULift.{v} A)) (u (by simp [shift]))
      (fun _ _ _ => Iff.rfl)
  exact viaArc s.showAt (fun i => t.dot (ULift.up.{v} i.2))
    (u (by simp [shift,Rooks.Size.dot])) (fun _ _ _ => Iff.rfl)

theorem connection {t : Size.{u+1}} {p} (h : p ∈ Rooks.next s t)
    (q : arc (fun x => key (s.showAt x)) (fun x => key (t.dot x)) ∈ base)
    (v : fixed (key (t.name (Type u))) ∈ base) (w : fixed (key (t.name Val.{u})) ∈ base) :
    expresses p := by
  simp [Rooks.next] at h
  rcases h with rfl|rfl|rfl
  · exact viaArc s.showAt (fun x => t.dot x) (baseRule q) (fun _ _ _ => Iff.rfl)
  · exact viaFixed v
  exact viaFixed w

theorem primitives {p} (h : p ∈ Rooks.pieces) : expresses p := by
  simp [Rooks.pieces] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via eqRule (fun _ _ _ => ⟨fun t => faithful t,congrArg key⟩)
  · exact viaArc (fun i : Nat => Rooks.small.dot i) (fun i => Rooks.small.dot (i+1))
      (baseRule (show successor ∈ _ from by simp [base])) (fun _ _ _ => Iff.rfl)
  all_goals
    refine viaFixed ?_
    simp [base,key,Rooks.small,Rooks.Size.dot,natural,put]

theorem interpret {p} (h : p ∈ Rooks.checks) : expresses p := by
  simp only [Rooks.checks,List.mem_append] at h
  rcases h with h|d
  case inr => exact raised link23 d
  rcases h with h|d
  case inr => exact raised link13 d
  rcases h with h|d
  case inr => exact raised link12 d
  rcases h with h|d
  case inr => exact raised link03 d
  rcases h with h|d
  case inr => exact raised link02 d
  rcases h with h|d
  case inr => exact raised link01 d
  rcases h with h|d
  case inr =>
    refine connection d ?_ ?_ ?_ <;>
      simp [base,key,Rooks.Size.dot,Rooks.large,Rooks.upper,put]
  rcases h with h|d
  case inr =>
    refine connection d ?_ ?_ ?_ <;>
      simp [base,key,Rooks.Size.dot,Rooks.middle,Rooks.large,put]
  rcases h with h|d
  case inr =>
    refine connection d ?_ ?_ ?_ <;>
      simp [base,key,Rooks.Size.dot,Rooks.small,Rooks.middle,put]
  rcases h with (((w|w)|w)|w)|w
  · exact primitives w
  · exact zone0.checks w
  · exact zone1.checks w
  · exact zone2.checks w
  exact zone3.checks w

end
end Locks
