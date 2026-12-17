import BinderyNative

namespace Bindery
open Classical
noncomputable section

open Locks

theorem identity : visible Eq 0 := by
  apply raw shelf.left.left firstColumn firstColumn (file 0)
  intro x y
  constructor
  · rintro rfl
    exact ⟨_,rfl,rfl⟩
  rintro ⟨_,p,q⟩
  exact injective (p.trans q.symm)

theorem branchA : visible Locks.left 0 := by
  apply raw shelf.left.right (nextColumn (nextColumn firstColumn)) firstColumn (file 0,file 0)
  intro x y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(plant y,plant z),rfl,rfl⟩
  rintro ⟨⟨w,t⟩,p,q⟩
  refine ⟨unplant t,injective ?_⟩
  rw [plant,right,q]
  exact p

theorem branchB : visible Locks.right 0 := by
  apply raw shelf.left.right (nextColumn (nextColumn firstColumn))
    (nextColumn firstColumn) (file 0,file 0)
  intro x y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(plant z,plant y),rfl,rfl⟩
  rintro ⟨⟨w,t⟩,p,q⟩
  refine ⟨unplant w,injective ?_⟩
  rw [plant,right,q]
  exact p

theorem offsets : visible weak 0 := by
  apply raw shelf.right firstColumn (nextColumn (nextColumn firstColumn)) (0,0)
  intro x y
  constructor
  · rintro ⟨i,j,rfl,rfl,e⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    exact ⟨(i,k),rfl,rfl⟩
  rintro ⟨⟨i,j⟩,p,q⟩
  exact ⟨i,i+j,injective p,injective q,Nat.le_add_right _ _⟩

theorem plusOne : visible successor 0 := by
  unfold successor
  exact general _ _ shelf.right Prod.fst firstColumn
    (nextColumn (nextColumn (nextColumn firstColumn))) (fun i => ⟨(i,0),rfl⟩) (0,0)

theorem constant {l : List (Spin → Spin)} (a : stock (sheet l)) (u : id ∈ l)
    {d : Object} (v : (fun _ : Spin => plant d) ∈ l) : visible (fixed d) 0 := by
  apply raw a u v (file 0)
  intro x y
  constructor
  · intro h
    exact ⟨plant x,rfl,congrArg _ h⟩
  rintro ⟨_,_,p⟩
  exact injective p

end
end Bindery
