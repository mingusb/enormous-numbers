import CensusMoves

/-! Coordinate charts for using the incidence algebra. A chart is a
uniform bijection with one of the simple spaces, at each carrier M. -/
namespace Census
noncomputable section
universe u v w

abbrev Sorts.{a} := Type 2 → Sort a
abbrev constant (α : Sort u) : Sorts.{u} := fun _ => α
abbrev arrows (F : Sorts.{u}) (G : Sorts.{v}) := fun M => F M → G M
abbrev points := fun M : Type 2 => M
abbrev series (F : Type 2 → Type u) := fun M => List (F M)

class Chart (F : Sorts.{u}) where
  axis : Axis
  en : ∀ M, F M → Space M axis
  de : ∀ M, Space M axis → F M
  read : ∀ M x, de M (en M x) = x
  fill : ∀ M x, en M (de M x) = x

abbrev axisOf (F : Sorts.{u}) [Chart F] := Chart.axis (F:=F)
def putAt {F : Sorts.{u}} [Chart F] (M : Type 2) (x : F M) : Coord M :=
  ⟨axisOf F,Chart.en M x⟩

instance : Chart points := ⟨.point,fun _ => id,fun _ => id,fun _ _ => rfl,fun _ _ => rfl⟩
instance : Chart (constant Nat) := ⟨.number,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Chart (constant Prop) := ⟨.truth,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Chart (constant Type) := ⟨.family,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Chart (constant Element) := ⟨.element,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Chart (constant (Type 1)) := ⟨.classOf,fun _ => id,fun _ => id,
  fun _ _ => rfl,fun _ _ => rfl⟩
instance : Chart (constant Member) := ⟨.member,fun _ => id,fun _ => id,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance arrowChart (F : Sorts.{u}) (G : Sorts.{v}) [Chart F] [Chart G] :
    Chart (arrows F G) where
  axis := .arrow (axisOf F) (axisOf G)
  en M f x := Chart.en M (f (Chart.de M x))
  de M f x := Chart.de M (f (Chart.en M x))
  read M f := by
    funext x
    simp only [Chart.read]
  fill M f := by
    funext x
    simp only [Chart.fill]

instance seriesChart (F : Type 2 → Type u) [Chart F] : Chart (series F) where
  axis := .series (axisOf F)
  en M := List.map (Chart.en M)
  de M := List.map (Chart.de M)
  read M l := by
    simp only [List.map_map]
    induction l <;> simp_all [Chart.read]
  fill M l := by
    change List (Space M (axisOf F)) at l
    simp only [List.map_map]
    induction l <;> simp_all [Chart.fill] <;> rfl

variable {F : Sorts.{u}} {G : Sorts.{v}} [Chart F] [Chart G] {M : Type 2}

theorem uniqueCoord {x y : F M} :
    putAt (F:=F) M x = putAt (F:=F) M y ↔ x = y := by
  constructor
  · intro e
    have p : Chart.en M x = Chart.en M y := eq_of_heq (Sigma.mk.inj e).2
    rw [← Chart.read M x,← Chart.read M y,p]
  exact fun e => congrArg (putAt (F:=F) M) e

theorem covers (F : Sorts.{u}) [Chart F] (z : Tape) (x : Coord M) (l) :
    valid (axisOf F) M z (x :: l) ↔ ∃ v : F M, x = putAt (F:=F) M v := by
  constructor
  · rintro ⟨w,r,e⟩
    refine ⟨Chart.de M w,?_⟩
    rw [putAt,Chart.fill]
    exact (List.cons.inj e).1
  rintro ⟨v,rfl⟩
  exact ⟨_,_,rfl⟩

theorem applied (f : F M → G M) (x : F M) (y : Coord M) (z l) :
    action M z (putAt (F:=arrows F G) M f :: putAt (F:=F) M x :: y :: l) ↔
    y = putAt (F:=G) M (f x) := by
  let v := Chart.en M x
  let g : Space M (.arrow (axisOf F) (axisOf G)) := Chart.en (F:=arrows F G) M f
  have r : g v = Chart.en M (f x) := by
    change Chart.en M (f (Chart.de M (Chart.en M x))) = _
    rw [Chart.read]
  constructor
  · rintro ⟨_,_,_,_,c,a,b,h,w,t,u,j⟩
    obtain ⟨eq1,c⟩ := List.cons.inj c
    obtain ⟨eq2,c⟩ := List.cons.inj c
    have eq3 := (List.cons.inj c).1
    have d := Sigma.mk.inj (eq1.trans t)
    have e : Axis.arrow (axisOf F) (axisOf G) = Axis.arrow a b := d.1
    obtain ⟨rfl,rfl⟩ := Axis.arrow.inj e
    have m : g = h := eq_of_heq d.2
    have n : v = w := eq_of_heq (Sigma.mk.inj (eq2.trans u)).2
    subst h w
    exact (eq3.trans j).trans (congrArg (Sigma.mk _) r)
  rintro rfl
  exact ⟨_,_,_,_,rfl,_,_,g,v,rfl,rfl,congrArg (Sigma.mk _) r.symm⟩

end
end Census
