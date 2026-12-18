import FusionPrimer

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
/- Each field of a column carries its own type. In the application
the type in the next field is the full function space on this field. -/
structure Column (E : Nat → Type) where
  val : (i : Nat) → E i

instance columnVessel {E : Nat → Type} [∀ i, Vessel (E i)] : Vessel (Column E) where
  carrier := (i : Nat) → Bin (E i)
  put x i := put (x.val i)
  get y := ⟨fun i => get (E i) (y i)⟩
  back x := congrArg Column.mk (funext fun i => put_back (x.val i))
  forth y := funext fun i => put_forth (y i)

theorem columnEq {E : Nat → Type} {a b : Column E} :
    a = b ↔ ∀ i, a.val i = b.val i := by
  constructor
  · rintro rfl i
    rfl
  intro h
  exact congrArg Column.mk (funext h)

def replaceAt {E : Nat → Type} (v : Column E) (i : Nat) (x : E i) : Column E :=
  ⟨fun j => if h : i = j then h ▸ x else v.val j⟩

theorem anyCell {E : Nat → Type} (v : Column E) (i : Nat) (x : E i) :
    ∃ a : Column E, a.val i = x :=
  ⟨replaceAt v i x, by simp [replaceAt]⟩

instance laneStore : (i : Nat) → Vessel (Lane i)
  | 0 => inferInstanceAs (Vessel Nat)
  | i+1 => @maps _ _ (laneStore i) (laneStore i)

instance tierStore : (i : Nat) → Vessel (Tier i)
  | 0 => inferInstanceAs (Vessel Tree)
  | i+1 => @maps _ _ (tierStore i) (tierStore i)

structure Cascade (E : Nat → Type) [∀ i, Vessel (E i)] : Prop where
  ground : Domain (E 0) 8
  rise : ∀ d, arrows (name (E d)) (name (E d)) = name (E (d+1))

theorem lanes : Cascade Lane := by
  constructor
  · exact Domain.num.weaken (n:=8) (by decide)
  intro d
  rfl

theorem levels : Cascade Tier := by
  constructor
  · exact tree.weaken (n:=8) (by decide)
  intro d
  rfl

def useLane (d : Nat) (f : Lane (d+1)) (x : Lane d) := f x
def useTier (d : Nat) (f : Tier (d+1)) (x : Tier d) := f x

theorem laneApply (d) (f : Lane (d+1)) (x : Lane d) :
    evaluate (.pair (name (Lane d)) (jar f)) (jar x) = jar (useLane d f x) :=
  application (f : Lane d → Lane d) x

theorem tierApply (d) (f : Tier (d+1)) (x : Tier d) :
    evaluate (.pair (name (Tier d)) (jar f)) (jar x) = jar (useTier d f x) :=
  application (f : Tier d → Tier d) x

end
end Fusion.Bridge
