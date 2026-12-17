import CaucusSeats

namespace Caucus
open Classical
noncomputable section

def circle (r : Conflict) (v : Roster) (i : Nat) := v.filter fun x => decide (r i x)
def rest (r : Conflict) (v : Roster) (i : Nat) := v.filter fun x => !decide (r i x)
def seated (l : List Committee) (i : Nat) := l.filter fun s => decide (s i)

variable {r : Conflict} {v : Roster} {s t : Committee} {x i : Nat} {l : List Committee}

theorem inside : x ∈ circle r v i ↔ x ∈ v ∧ r i x := by simp [circle]
theorem outside : x ∈ rest r v i ↔ x ∈ v ∧ ¬ r i x := by simp [rest]
theorem picked : s ∈ seated l i ↔ s ∈ l ∧ s i := by simp [seated]

theorem split (r v i) : (circle r v i).length + (rest r v i).length = v.length := by
  rw [← List.length_append]
  exact (List.filter_append_perm _ _).length_eq

theorem full.forced (f : full r v s) (p : i ∈ v) (a : s i) (q : x ∈ v) (e : r i x) :
    s x ↔ i = x := ⟨fun h => f.1 i p x q a h e,fun h => h ▸ a⟩

theorem full.reduce (f : full r v s) (sym : graph r) (p : i ∈ v) (a : s i) : full r (rest r v i) s := by
  refine ⟨fun x u y b => f.1 x (outside.mp u).1 y (outside.mp b).1,?_⟩
  intro x u
  obtain ⟨w,z⟩ := outside.mp u
  obtain ⟨y,c,d,g⟩ := f.2 x w
  have no : ¬ r i y := by
    intro h
    have e := (f.forced p a c h).mp g
    subst y
    exact z (sym.2 _ _ d)
  exact ⟨y,outside.mpr ⟨c,no⟩,d,g⟩

theorem family.reduce (u : family r v l) (sym : graph r) (p : i ∈ v) :
    family r (rest r v i) (seated l i) := by
  constructor
  · intro s e
    exact (u.1 s (picked.mp e).1).reduce sym p (picked.mp e).2
  have q : (seated l i).Pairwise (distinct v) := u.2.filter _
  apply q.imp_of_mem
  intro s t a b d e
  apply d
  intro x h
  by_cases g : r i x
  · have c := picked.mp a
    have w := picked.mp b
    exact ((u.1 s c.1).forced p c.2 h g).trans ((u.1 t w.1).forced p w.2 h g).symm
  exact e x (outside.mpr ⟨h,g⟩)

end
end Caucus
