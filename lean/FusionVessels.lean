import FusionAtoms

/-! A vessel records how the material is stored. The two identities
prevent accidental identification or loss of a possible sample. -/

namespace Fusion
noncomputable section

universe u v w
class Vessel (X : Type u) where
  carrier : Type 8
  put : X → carrier
  get : carrier → X
  back : ∀ x, get (put x) = x
  forth : ∀ x, put (get x) = x

abbrev Bin (X : Type u) [v : Vessel X] := v.carrier
abbrev put {X : Type u} [Vessel X] (x : X) : Bin X := Vessel.put x
abbrev get (X : Type u) [Vessel X] (x : Bin X) : X := Vessel.get x
def name (X : Type u) [Vessel X] := Dot.space (Bin X)
def jar {X : Type u} [Vessel X] (x : X) := Dot.point (put x)
def prepared {X : Type u} [Vessel X] (x : X) := emit (jar x)
def stock (X : Type u) [Vessel X] := emit (name X)

variable {X : Type u} {Y : Type v} {Z : Type w}

@[instance_reducible] def vesselOf [Vessel Y] (f : X → Y) (g : Y → X)
    (a : ∀ x, g (f x) = x) (b : ∀ y, f (g y) = y) : Vessel X where
  carrier := Bin Y
  put x := put (f x)
  get y := g (get Y y)
  back x := by simp only [put,get,Vessel.back,a]
  forth y := by simp only [put,get,b,Vessel.forth]

@[instance_reducible] def ground (X : Type) : Vessel X where
  carrier := Ground X
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel Nat := ground _
instance : Vessel Prop := ground _
instance : Vessel Unit := ground _
instance : Vessel Empty := ground _
instance : Vessel Int := ground _
instance : Vessel Bool := ground _

instance maps [Vessel X] [Vessel Y] : Vessel (X → Y) where
  carrier := Bin X → Bin Y
  put f x := put (f (get X x))
  get g x := get Y (g (put x))
  back f := by funext x; simp only [put,get,Vessel.back]
  forth g := by funext x; simp only [put,get,Vessel.forth]

instance pairs [Vessel X] [Vessel Y] : Vessel (X × Y) where
  carrier := Bin X × Bin Y
  put p := (put p.1,put p.2)
  get p := (get X p.1,get Y p.2)
  back p := by simp only [get,put,Vessel.back]
  forth p := by simp only [get,put,Vessel.forth]

instance choices [Vessel X] [Vessel Y] : Vessel (X ⊕ Y) where
  carrier := Bin X ⊕ Bin Y
  put := Sum.map put put
  get := Sum.map (get X) (get Y)
  back p := by cases p <;> simp [Sum.map,get,put,Vessel.back]
  forth p := by cases p <;> simp [Sum.map,get,put,Vessel.forth]

instance chains [Vessel X] : Vessel (List X) where
  carrier := List (Bin X)
  put := List.map put
  get := List.map (get X)
  back p := by
    induction p with
    | nil => rfl
    | cons x p ih => simp only [List.map_cons,ih,get,put,Vessel.back]
  forth p := by
    induction p with
    | nil => rfl
    | cons x p ih => simp only [List.map_cons,ih,get,put,Vessel.forth]

instance sub [Vessel X] {p : X → Prop} : Vessel (Subtype p) where
  carrier := {x : Bin X // p (get X x)}
  put x := ⟨put x.val, by simp only [get,put,Vessel.back];exact x.property⟩
  get y := ⟨get X y.val, y.property⟩
  back x := Subtype.ext (Vessel.back _)
  forth y := Subtype.ext (Vessel.forth _)

end
end Fusion
