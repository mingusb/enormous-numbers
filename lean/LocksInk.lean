import LocksView

namespace Locks
open Classical
noncomputable section

open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

variable {s : Size.{u}} {t : Size.{max u v}}

open Distances (Sample Row Column Ink pigment ink0 ink1 ink2 ink3 ink4)

inductive linked : Ink → Object → Prop where
  | low (v) : linked (ink0 v) (ground v)
  | mid (v) : linked (ink1 v) (first v)
  | high (v) : linked (ink2 v) (second v)
  | top (v) : linked (ink3 v) (third v)
  | full (v) : linked (ink4 v) (.literal 4 v)

theorem links (c : Card) : linked (pigment c) (key c) := by
  cases c with
  | low => exact .low _
  | mid => exact .mid _
  | high => exact .high _
  | top => exact .top _
  | sky => exact .full _

theorem linked.exact {i j x y} (a : linked i x) (b : linked j y) :
    x = y ↔ i = j := by
  cases a <;> cases b <;> simp only [ground,first,second,third,
    ink0,ink1,ink2,ink3,ink4,Object.literal.injEq,Prod.mk.injEq]
  all_goals
    constructor
    · rintro ⟨q,t⟩
      first | contradiction | exact ⟨q,t⟩ | exact ⟨q,by rw [ULift.up.inj (valEq t)]⟩
    · rintro ⟨q,t⟩
      first
      | contradiction
      | exact ⟨q,t⟩
      | exact ⟨q,by rw [Distances.packed (Distances.packed (Distances.packed (Distances.packed t)))]⟩
      | exact ⟨q,by rw [Distances.packed (Distances.packed (Distances.packed t))]⟩
      | exact ⟨q,by rw [Distances.packed (Distances.packed t)]⟩
      | exact ⟨q,by rw [Distances.packed t]⟩

def legible (p : Column) := ∃ f, (∀ i, linked (p i) (f i)) ∧ computes row f 16

theorem rendered.read {p} (a : rendered p) : legible p := by
  obtain ⟨f,h,d⟩ := a
  exact ⟨_,fun i => by rw [h]; exact links _,d⟩

end
end Locks
