import LocksInk

namespace Locks
open Classical
noncomputable section

open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

variable {s : Size.{u}} {t : Size.{max u v}}

open Distances (Sample Row Column Ink pigment ink0 ink1 ink2 ink3 ink4)
variable {a : Row → Sample.{u}} {v₀ : Val.{u} → Ink}
    {t₀ : Val.{u+1} → Ink} {p : Column}

theorem Tray.spaces (d : Tray s a v₀ t₀)
    (r : Val.{u} → Object) (h : ∀ x, linked (t₀ (put x)) (r x))
    (q : arc (data s) r ∈ base) (w : p ∈ Distances.spaces a t₀) : legible p := by
  have l := d.get.left.left
  have b := d.get.left.right
  have v := d.get.right.left.left
  have t := d.get.right.left.right
  simp [Distances.spaces] at w
  rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rendered.read ⟨_,fun _ => d.showType _,l.raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,b.raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.kindOf v).raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.kindOf t).raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.products l b).raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.arrow l b).raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.sequence l).raise (by decide)⟩
  exact ⟨_,fun i => h (a i).v,(applyArc d.here.points (baseRule q) v).raise (by decide)⟩

theorem Tray.promote (d : Tray s a v₀ t₀) {q : Val.{max u v} → Ink}
    {r : Val.{(max u v)+1} → Ink} {b} (z : Tray t b q r)
    (l : crossed.{u,v} s t) (w : p ∈ Distances.promoted.{u,v} a q r) : rendered p := by
  simp [Distances.promoted] at w
  rcases w with rfl|rfl
  · have g := applyArc d.here.points (l:=fun v' => key (t.dot (ULift.up.{v} v'.2)))
      (l (by simp [shift,Rooks.Size.dot])) d.get.right.left.left
    exact ⟨_,fun _ => z.showVal _,g.raise (by decide)⟩
  have g := applyArc d.here.tags (l:=fun A => key (t.name (ULift.{v} A)))
    (l (by simp [shift])) d.get.left.left
  exact ⟨_,fun _ => z.showType _,g.raise (by decide)⟩

end
end Locks
