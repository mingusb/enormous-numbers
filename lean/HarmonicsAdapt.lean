import HarmonicsSupply

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w

abbrev Sorts.{k} := Type 2 → Type k
abbrev fixedAt (α : Type u) : Sorts.{u} := fun _ => α
abbrev varying : Sorts.{2} := fun Y => Y
abbrev wires (F : Sorts.{u}) (G : Sorts.{v}) := fun Y => F Y → G Y
abbrev bundle (F : Sorts.{u}) (G : Sorts.{v}) := fun Y => F Y × G Y
abbrev buses (F : Sorts.{u}) := fun Y => List (F Y)

class Pass (F : Sorts.{u}) where
  rail : Jack
  pack : ∀ Y, F Y → port Y rail
  read : ∀ Y, port Y rail → F Y
  back : ∀ Y x, read Y (pack Y x) = x
  forth : ∀ Y x, pack Y (read Y x) = x

abbrev jack (F : Sorts.{u}) [Pass F] := Pass.rail (F:=F)
abbrev code (F : Sorts.{u}) [Pass F] := Pass.pack (F:=F)
abbrev raw (F : Sorts.{u}) [Pass F] := Pass.read (F:=F)

instance : Pass (fixedAt Unit) := ⟨.unit,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass (fixedAt Bool) := ⟨.bit,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass (fixedAt Prop) := ⟨.flag,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass (fixedAt Nat) := ⟨.time,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass varying := ⟨.free,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass (fixedAt Type) := ⟨.domain,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass (fixedAt Point.{0}) := ⟨.small,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass (fixedAt (Type 1)) := ⟨.family,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass (fixedAt Point.{1}) := ⟨.member,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass (fixedAt (Type 2)) := ⟨.space,fun _ => id,fun _ => id,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Pass (fixedAt Point.{2}) := ⟨.point,fun _ => id,fun _ => id,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance (F : Sorts.{u}) (G : Sorts.{v}) [Pass F] [Pass G] : Pass (bundle F G) where
  rail := tensor (jack F) (jack G)
  pack Y v := (code F Y v.1,code G Y v.2)
  read Y v := (raw F Y v.1,raw G Y v.2)
  back Y v := by simp only [code,raw,Pass.back]
  forth Y v := by simp only [code,raw,Pass.forth]; rfl

instance (F : Sorts.{u}) (G : Sorts.{v}) [Pass F] [Pass G] : Pass (wires F G) where
  rail := .map (jack F) (jack G)
  pack Y f x := code G Y (f (raw F Y x))
  read Y f x := raw G Y (f (code F Y x))
  back Y f := funext fun x => by simp only [code,raw,Pass.back]
  forth Y f := funext fun x => by simp only [code,raw,Pass.forth]

instance (F : Sorts.{u}) [Pass F] : Pass (buses F) where
  rail := bus (jack F)
  pack Y := List.map (code F Y)
  read Y := List.map (raw F Y)
  back Y x := by
    rw [List.map_map]
    induction x <;> simp_all only [List.map_nil,List.map_cons,Function.comp_apply,code,raw,Pass.back]
  forth Y x := by
    change List (port Y (jack F)) at x
    rw [List.map_map]
    induction x <;> simp_all only [List.map_nil,List.map_cons,Function.comp_apply,code,raw,Pass.forth] <;> rfl

end
end Harmonics
