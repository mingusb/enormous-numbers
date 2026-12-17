import LocksCode

namespace Locks
open Classical
noncomputable section

open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

variable {s : Size.{u}} {t : Size.{max u v}}

theorem cardDomain : domain key 17 := by
  have s := (((zone0.objects.or zone1.objects).or zone2.objects).or zone3.objects).or zone3.types
  apply (s.raise (by decide : _ ≤ 17)).change
  intro i
  constructor
  · rintro ((((⟨v,d⟩|⟨v,d⟩)|⟨v,d⟩)|⟨v,d⟩)|⟨v,d⟩)
    · exact ⟨.low v,d⟩
    · exact ⟨.mid v,d⟩
    · exact ⟨.high v,d⟩
    · exact ⟨.top v,d⟩
    exact ⟨.sky v,d⟩
  rintro ⟨x,rfl⟩
  cases x with
  | low v => exact .inl (.inl (.inl (.inl ⟨v,rfl⟩)))
  | mid v => exact .inl (.inl (.inl (.inr ⟨v,rfl⟩)))
  | high v => exact .inl (.inl (.inr ⟨v,rfl⟩))
  | top v => exact .inl (.inr ⟨v,rfl⟩)
  | sky v => exact .inr ⟨v,rfl⟩

def expresses (p : Check) :=
  ∀ ⦃I : Type 5⦄ ⦃e : I → Object⦄ ⦃n⦄ ⦃x y z : I → Card⦄,
    computes e (fun i => key (x i)) n → computes e (fun i => key (y i)) n →
    computes e (fun i => key (z i)) n →
    answers e (fun i => p (x i) (y i) (z i)) (n+24)

theorem via {p : Check} {r} (u : made r 0)
    (h : ∀ x y z, r (key x) (key y) ↔ p x y z) : expresses p := by
  intro I e n x y z f g _
  exact ((computes.test u f g).raise (by omega)).change (fun i => h _ _ _)

theorem joint {p : Check} {r} (u : made r 0)
    (h : ∀ x y z, r (.pair (key x) (key y)) (key z) ↔ p x y z) : expresses p := by
  intro I e n x y z f g t
  exact ((computes.test u (f.join g) t).raise (by omega)).change (fun i => h _ _ _)

theorem viaArc {A : Type v} (f g : A → Card) {p : Check}
    (u : made (arc (fun t => key (f t)) (fun t => key (g t))) 0)
    (h : ∀ x y z, p x y z ↔ ∃ i, x = f i ∧ y = g i) : expresses p := by
  refine via u ?_
  intro x y z
  rw [h]
  exact exists_congr fun _ => and_congr
    ⟨fun a => faithful a,congrArg key⟩ ⟨fun a => faithful a,congrArg key⟩

theorem viaBoth {A : Type v} {B : Type w} (f : A → Card) (g : B → Card) (l : A → B → Card)
    {p : Check}
    (u : made (both (fun t => key (f t)) (fun t => key (g t)) (fun i j => key (l i j))) 0)
    (h : ∀ x y z, p x y z ↔ ∃ i j, x = f i ∧ y = g j ∧ z = l i j) : expresses p := by
  refine joint u ?_
  intro x y z
  rw [h]
  constructor
  · rintro ⟨i,j,d,w⟩
    obtain ⟨a,b⟩ := Object.pair.inj d
    exact ⟨i,j,faithful a,faithful b,faithful w⟩
  rintro ⟨i,j,rfl,rfl,rfl⟩
  exact ⟨i,j,rfl,rfl⟩

theorem viaFixed {x} (v : fixed (key x) ∈ base) : expresses (Rooks.fixedCard x) := by
  intro I e n a b c r _ _
  exact ((r.same (pure v e)).raise (by omega)).change
    (fun _ => ⟨fun d => faithful d,congrArg key⟩)

end
end Locks
