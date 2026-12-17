import ExchangeMantel

namespace Exchanges
open Classical
noncomputable section

def cross (a : List Nat) : Net := fun i j => decide ((i ∈ a) ≠ (j ∈ a))

theorem legalCross (a) : legal (cross a) := by
  refine ⟨fun i => by simp [cross],fun i j => by
    by_cases f : i ∈ a <;> by_cases g : j ∈ a <;> simp [cross,f,g],?_⟩
  intro i j k
  by_cases x : i ∈ a <;> by_cases y : j ∈ a <;> by_cases z : k ∈ a <;> simp [cross,x,y,z]

theorem glue (r : Net) (a b l) : arcs r (a++b) l = arcs r a l + arcs r b l := by
  induction a with
  | nil => simp [arcs]
  | cons i a ih => simp [arcs,ih,Nat.add_assoc]

theorem cost {a b : List Nat} (h : (a++b).Nodup) :
    wires (cross a) (a++b) = a.length * b.length := by
  have d (x) (t : x ∈ b) : x ∉ a := fun p => (List.nodup_append.mp h).2.2 x p x t rfl
  have x : arcs (cross a) a a = 0 := vacant fun _ i _ j => by simp [cross,i,j]
  have y : arcs (cross a) b b = 0 := vacant fun _ i _ j => by simp [cross,d _ i,d _ j]
  have z : arcs (cross a) a b = a.length*b.length := full fun _ i _ j => by simp [cross,i,d _ j]
  have s := legalCross a
  rw [wires,glue,reverse s a (a++b),reverse s b (a++b),glue,glue,x,y,reverse s b a,z]
  omega

theorem split (l : List Nat) (h : l.Nodup) :
    ∃ r, legal r ∧ wires r l = quarter l.length := by
  let a := l.take (l.length/2)
  let b := l.drop (l.length/2)
  have w : a ++ b = l := List.take_append_drop _ _
  refine ⟨cross a,legalCross a,?_⟩
  have t : (a++b).Nodup := w.symm ▸ h
  have u := cost t
  rw [w] at u
  rw [u,middle]
  simp [a,b,Nat.div_le_self]

theorem found {P : Nat → Prop} {l : List Nat} (u : l.Nodup)
    (v : ∀ i, i ∈ l ↔ P i) :
    attainable P (quarter l.length) ∧ ∀ t, attainable P t → t ≤ quarter l.length := by
  obtain ⟨r,g,w⟩ := split l u
  refine ⟨⟨l,r,u,fun i x => (v i).mp x,g,w⟩,?_⟩
  rintro _ ⟨b,s,f,e,p,rfl⟩
  have t : b.length ≤ l.length := f.length_le_of_subset fun {i} h => (v i).mpr (e _ h)
  exact Nat.le_trans (mantel p b) (Nat.div_le_div_right (Nat.mul_le_mul t t))

theorem optimal {P : Nat → Prop} {l : List Nat} (u : l.Nodup) (v : ∀ i, i ∈ l ↔ P i) :
    capacity P = quarter l.length := by
  have t := found u v
  have z : ∃ m, attainable P m ∧ ∀ r, attainable P r → r ≤ m := ⟨_,t⟩
  rw [capacity,dite_eq_left z]
  exact Nat.le_antisymm (t.2 _ (choose_spec z).1) ((choose_spec z).2 _ t.1)

end
end Exchanges
