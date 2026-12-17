import RooksParcel

namespace Rooks
open Classical
noncomputable section


variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

section
variable (e : Desk I)

theorem baseNat : label e small (fun _ => Nat) 0 :=
  known (fromPieces (show fixedCard (small.name Nat) ∈ _ from by simp [pieces])) e

theorem highNat : label e upper (fun _ => ULift.{3} Nat) 12 :=
  label.up inSmall up03 (baseNat e)

theorem baseProp : label e small (fun _ => Prop) 0 :=
  known (fromPieces (show fixedCard (small.name Prop) ∈ _ from by simp [pieces])) e

theorem highProp : label e upper (fun _ => ULift.{3} Prop) 12 :=
  label.up inSmall up03 (baseProp e)

theorem baseBool : label e small (fun _ => Bool) 0 :=
  known (fromPieces (show fixedCard (small.name Bool) ∈ _ from by simp [pieces])) e

theorem highBool : label e upper (fun _ => ULift.{3} Bool) 12 :=
  label.up inSmall up03 (baseBool e)

theorem baseUnit : label e small (fun _ => Unit) 0 :=
  known (fromPieces (show fixedCard (small.name Unit) ∈ _ from by simp [pieces])) e

theorem highUnit : label e upper (fun _ => ULift.{3} Unit) 12 :=
  label.up inSmall up03 (baseUnit e)

theorem baseZero : item e small (fun _ => (0 : Nat)) 0 :=
  known (fromPieces (show fixedCard (small.dot (0 : Nat)) ∈ _ from by simp [pieces])) e

theorem highZero : item e upper (fun _ => ULift.up.{3} (0 : Nat)) 12 :=
  item.up inSmall up03 (baseZero e)

theorem baseFlag : item e small (fun _ => True) 0 :=
  known (fromPieces (show fixedCard (small.dot True) ∈ _ from by simp [pieces])) e

theorem highFlag : item e upper (fun _ => ULift.up.{3} True) 12 :=
  item.up inSmall up03 (baseFlag e)

theorem baseBit : item e small (fun _ => true) 0 :=
  known (fromPieces (show fixedCard (small.dot true) ∈ _ from by simp [pieces])) e

theorem highBit : item e upper (fun _ => ULift.up.{3} true) 12 :=
  item.up inSmall up03 (baseBit e)

theorem baseUnitValue : item e small (fun _ => ()) 0 :=
  known (fromPieces (show fixedCard (small.dot ()) ∈ _ from by simp [pieces])) e

theorem highUnitValue : item e upper (fun _ => ULift.up.{3} ()) 12 :=
  item.up inSmall up03 (baseUnitValue e)

theorem baseSpace0 : label e middle (fun _ => Type 0) 0 :=
  known (more0 (show fixedCard (middle.name (Type 0)) ∈ _ from by simp [next])) e

theorem basePoint0 : label e middle (fun _ => Parcel.{0}) 0 :=
  known (more0 (show fixedCard (middle.name (Parcel.{0})) ∈ _ from by simp [next])) e

theorem baseSpace1 : label e large (fun _ => Type 1) 0 :=
  known (more1 (show fixedCard (large.name (Type 1)) ∈ _ from by simp [next])) e

theorem basePoint1 : label e large (fun _ => Parcel.{1}) 0 :=
  known (more1 (show fixedCard (large.name (Parcel.{1})) ∈ _ from by simp [next])) e

theorem baseSpace2 : label e upper (fun _ => Type 2) 0 :=
  known (more2 (show fixedCard (upper.name (Type 2)) ∈ _ from by simp [next])) e

theorem basePoint2 : label e upper (fun _ => Parcel.{2}) 0 :=
  known (more2 (show fixedCard (upper.name (Parcel.{2})) ∈ _ from by simp [next])) e

end

theorem advanceOne {j : I → Nat} (r : item e small j n) :
    item e small (fun i => j i+1) (n+12) := by
  apply calcAt.transform r (fromPieces (show advance ∈ _ from by simp [pieces]))
  intro i z
  constructor
  · rintro ⟨k,b,c⟩
    rw [← inSmall.one b] at c
    exact c
  exact fun g => ⟨j i,rfl,g⟩

theorem truth {u : I → ULift.{3} Prop} (r : item e upper u n) :
    query e (fun i => (u i).down) (max n 12+4) := by
  apply (item.test inUpper r (highFlag e)).change
  intro i
  exact ⟨fun h => by rw [h]; exact True.intro,
    fun h => ULift.ext (propext ⟨fun _ => trivial,fun _ => h⟩)⟩

theorem query.toFlag (d : query e p n) :
    item e upper (fun i => ULift.up.{3} (p i)) (n+43) := by
  apply calcAt.later
  · apply item.byGraph (highProp e)
    apply ((truth (e.point _)).iff (d.pull (e.overOld _))).change
    intro i
    exact ⟨fun h => ULift.ext (propext h),fun h => by rw [h]⟩
  omega

theorem highFalse (e : Desk I) : item e upper (fun _ => ULift.up.{3} false) 39 := by
  refine calcAt.later (item.byGraph (m:=17) (highBool e) ?_) ?_
  · apply (item.test inUpper (e.point _) (highBit _)).flip.change
    intro j
    cases j with
    | mk i w =>
      cases w with
      | up w => cases w <;> simp
  decide

end
end Rooks
