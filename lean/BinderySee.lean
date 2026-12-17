import BinderyEncode

namespace Bindery
open Classical
noncomputable section

open Locks

def visible (r : Rel) (n : Nat) :=
  ∀ i j, drawn (fun s => r (unplant (s i)) (unplant (s j))) n

variable {r q : Rel} {n m : Nat}

theorem visible.raise (h : visible r n) (u : n ≤ m) : visible r m :=
  fun i j => (h i j).raise u

theorem visible.converse (h : visible r n) : visible (backwards r) n :=
  fun i j => h j i

theorem visible.complement (h : visible r n) : visible (outside r) (n+1) :=
  fun i j => (h i j).neg

theorem visible.intersection (h : visible r n) (t : visible q n) :
    visible (meet r q) (n+1) := fun i j => (h i j).and (t i j)

theorem spare (i j : Site) : ∃ k, i ≠ k ∧ j ≠ k := by
  cases i <;> cases j <;> first
    | exact ⟨.a,by decide⟩
    | exact ⟨.b,by decide⟩
    | exact ⟨.c,by decide⟩

theorem visible.path (h : visible r n) (t : visible q n) :
    visible (through r q) (n+2) := by
  intro i j
  obtain ⟨k,u,v⟩ := spare i j
  apply (((h i k).and (t k j)).choose k).congr
  intro s
  simp only [driftOther u,driftOther v,driftSame,through]
  constructor
  · rintro ⟨x,b⟩
    exact ⟨_,b⟩
  rintro ⟨x,b⟩
  exact ⟨plant x,by rw [back];exact b⟩

theorem raw {A : Type u} {l : List (A → Spin)} (h : sheet l ⊆ seed)
    {f g} (a : f ∈ l) (b : g ∈ l) (z : A)
    (e : ∀ x y, r x y ↔ ∃ w, plant x = f w ∧ plant y = g w) :
    visible r 0 := by
  intro i j
  apply (read h a b z i j).congr
  intro s
  rw [e,right,right]

end
end Bindery
