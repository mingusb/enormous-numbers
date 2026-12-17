import BinderyBase

namespace Bindery
open Classical
noncomputable section

open Locks

theorem primaries : seen operations := by
  apply typing
  unfold base
  refine .push (.push (.cons identity (.cons branchA
    (.cons branchB (.cons plusOne (.cons offsets .nil))))) ?_)
    (.cons (boxed data0) (.cons (boxed data1) (.cons (boxed data2) (.cons (boxed data3) .nil))))
  simp only [List.map_cons,List.map_nil]
  repeat' first
    | exact seen.nil
    | refine .cons (constant shelf.left.left firstColumn ?_) ?_
    | exact firstColumn
    | apply nextColumn

theorem flatSize {A : Type u} {B : Type v} {n : Nat} (l : List A) (f : A → List B)
    (u : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,List.length_cons,
      u,ih,Nat.succ_mul,Nat.add_comm]

theorem sizeOfTable {A : Type u} (c : List (A → Spin)) :
    (sheet c).length = c.length * (c.length * 9) := by
  unfold sheet
  apply flatSize
  intro f
  apply flatSize
  intro g
  rfl

theorem seedSize : seed.length = 7228 := by
  simp only [seed,scales,level0,level1,level2,level3,readings,view,List.length_cons,
    List.length_append,sizeOfTable,List.length_nil]

end
end Bindery
