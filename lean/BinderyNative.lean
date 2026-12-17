import BinderyFrame

namespace Bindery
open Classical
noncomputable section

open Locks

theorem tags.{i,j} (a : Val.{i} → Object) (b : Type i → Object)
    (c : Val.{max i j} → Object) (d : Type (max i j) → Object)
    (h : stock (view.{i,j} (plant ∘ a) (plant ∘ b) (plant ∘ c) (plant ∘ d))) :
    seen (shift.{i,j} a b c d) :=
  .cons (frames h.left _ _ firstColumn (nextColumn firstColumn) point)
    (.cons (frames h.right _ _ firstColumn (nextColumn firstColumn) point.1) .nil)

theorem data0 : shelves ground (fun A => first (put A)) (fun v => first (put v)) :=
  shelf0.left.left.left.left
theorem data1 : shelves first (fun A => second (put A)) (fun v => second (put v)) :=
  shelf1.left.left.left
theorem data2 : shelves second (fun A => third (put A)) (fun v => third (put v)) :=
  shelf2.left.left
theorem data3 : shelves third fourth (fun v => .literal 4 (put v)) :=
  shelf3.left

theorem typing (h : seen base) : seen operations := by
  unfold operations
  refine .push ?_ (tags.{2,3} second (fun A => third (put A)) third fourth shelf2.right)
  refine .push ?_ (tags.{1,3} first (fun A => second (put A)) third fourth shelf1.right)
  refine .push ?_ (tags.{1,2} first (fun A => second (put A)) second (fun A => third (put A)) shelf1.left.right)
  refine .push ?_ (tags.{0,3} ground (fun A => first (put A)) third fourth shelf0.right)
  refine .push ?_ (tags.{0,2} ground (fun A => first (put A)) second (fun A => third (put A)) shelf0.left.right)
  refine .push ?_ (tags.{0,1} ground (fun A => first (put A)) first (fun A => second (put A)) shelf0.left.left.right)
  refine .push ?_ (tags.{3,3} third fourth third fourth shelf3.right)
  refine .push ?_ (tags.{2,2} second (fun A => third (put A)) second (fun A => third (put A)) shelf2.left.right)
  refine .push ?_ (tags.{1,1} first (fun A => second (put A)) first (fun A => second (put A)) shelf1.left.left.right)
  refine .push ?_ (tags.{0,0} ground (fun A => first (put A)) ground (fun A => first (put A)) shelf0.left.left.left.right)
  exact ((((h.push (allReadings data0)).push (allReadings data1)).push
    (allReadings data2)).push (allReadings data3))

end
end Bindery
