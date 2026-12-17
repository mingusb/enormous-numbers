import LocksSample

namespace Locks
open Classical
noncomputable section

open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

variable {s : Size.{u}} {t : Size.{max u v}}

open Distances (Sample Row Column pigment)

def rendered (p : Column) := ∃ f : Row → Card, (∀ i, p i = pigment (f i)) ∧
  computes row (fun i => key (f i)) 16

variable {a : Row → Sample.{u}} {v₀ : Val.{u} → Distances.Ink}
    {t₀ : Val.{u+1} → Distances.Ink}

structure Tray (s : Size.{u}) (a : Row → Sample.{u}) (v₀ : Val.{u} → Distances.Ink)
    (t₀ : Val.{u+1} → Distances.Ink) : Prop where
  here : Zone s
  showVal : ∀ x, v₀ x = pigment (s.showAt x)
  showType : ∀ A, t₀ (put A) = pigment (s.name A)
  get : computes row (fun i => sheet s (a i)) 3

theorem tray0 : Tray Rooks.small Row.a Distances.ink0 Distances.ink1 :=
  ⟨zone0,fun _ => rfl,fun _ => rfl,(computes.self row).right.left.left⟩

theorem tray1 : Tray Rooks.middle Row.b Distances.ink1 Distances.ink2 :=
  ⟨zone1,fun _ => rfl,fun _ => rfl,(computes.self row).right.left.right⟩

theorem tray2 : Tray Rooks.large Row.c Distances.ink2 Distances.ink3 :=
  ⟨zone2,fun _ => rfl,fun _ => rfl,(computes.self row).right.right.left⟩

theorem tray3 : Tray Rooks.upper Row.d Distances.ink3 Distances.ink4 :=
  ⟨zone3,fun _ => rfl,fun _ => rfl,(computes.self row).right.right.right⟩

variable {p : Column}

theorem Tray.points (d : Tray s a v₀ t₀) (h : p ∈ Distances.specimens a v₀) :
    rendered p := by
  have f := d.get.right.left.left
  have g := d.get.right.left.right
  have u := d.get.right.right.left
  have l := d.get.right.right.right
  simp [Distances.specimens] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,fun _ => d.showVal _,f.raise (by decide)⟩
  · exact ⟨_,fun _ => d.showVal _,g.raise (by decide)⟩
  · exact ⟨_,fun _ => d.showVal _,u.raise (by decide)⟩
  · have v := d.here.run (f:=fun i => (a i).fn) f g u
    exact ⟨_,fun _ => d.showVal _,v.raise (by decide)⟩
  · exact ⟨_,fun _ => d.showVal _,(d.here.pair f g).raise (by decide)⟩
  · exact ⟨_,fun _ => d.showVal _,l.raise (by decide)⟩
  · have v := d.here.cons (l:=fun i => (a i).seq) f l
    exact ⟨_,fun _ => d.showVal _,v.raise (by decide)⟩
  exact ⟨_,fun _ => d.showVal _,(d.here.nil d.get.left.left).raise (by decide)⟩

end
end Locks
