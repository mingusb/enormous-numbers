import ColorSubdivision

namespace TreeColors
open Classical
noncomputable section
namespace Octahedron

abbrev Atom := Nat × Bool
abbrev Side := List Atom
def flip (a : Atom) : Atom := (a.1,!a.2)
def clean (l : Side) := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b
def begins (l : Side) := ∃ a ∈ l, a.2 = true ∧ ∀ b ∈ l, a.1 ≤ b.1

theorem sign {l : Side} (e : l ≠ []) (h : clean l) :
    begins (l.map flip) ↔ ¬begins l := by
  constructor
  · rintro ⟨b,t,u,v⟩ ⟨a,w,p,q⟩
    obtain ⟨r,t',rfl⟩ := List.mem_map.mp t
    have m : r.1 ≤ a.1 := v (flip a) (List.mem_map.mpr ⟨a,w,rfl⟩)
    have eq := h r t' a w (Nat.le_antisymm m (q r t'))
    simp [eq,flip,p] at u
  intro k
  have w : ∃ i, ∃ a ∈ l, a.1 = i := by
    cases l with
    | nil => contradiction
    | cons a l => exact ⟨_,a,List.mem_cons_self,rfl⟩
  obtain ⟨i,⟨a,p,rfl⟩,q⟩ := naturalsLeast _ w
  have b : a.2 ≠ true := fun v => k ⟨a,p,v,fun r s => q _ ⟨r,s,rfl⟩⟩
  refine ⟨_,List.mem_map.mpr ⟨a,p,rfl⟩,by simp [flip,b],?_⟩
  intro r s
  obtain ⟨x,t,rfl⟩ := List.mem_map.mp s
  exact q _ ⟨x,t,rfl⟩

def index : Nat → Test Atom
  | 0,l => decide (l = [])
  | k+1,l => if begins l then boundary (index k) l else false

theorem indexSymm (k) : symmetric (index k) := by
  induction k with
  | zero =>
    intro l t p
    simp only [index,show l=[] ↔ t=[] by
      rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,p.length_eq]]
  | succ k ih =>
    intro l t p
    rw [index,index,permute ih p]
    have e : begins l ↔ begins t := by unfold begins;simp only [p.mem_iff]
    rw [propext e]

theorem doublers (k) (a l) : index k (a::a::l) = false := by
  induction k generalizing l with
  | zero => simp [index]
  | succ k ih =>
    rw [index,boundary,boundary,show cone a (cone a (index k)) = (fun _ => false) from
      funext ih,zero]
    simp [cone]

theorem distinct {l : Side} {n} (h : index n l = true) : l.Nodup := by
  suffices ∀ (t : Side), ¬t.Nodup → ∃ a s, t.Perm (a::a::s) by
    apply Classical.byContradiction
    intro a
    obtain ⟨x,s,e⟩ := this _ a
    rw [indexSymm _ e,doublers] at h
    contradiction
  intro t
  induction t with
  | nil => simp
  | cons x t ih =>
    intro e
    by_cases p : x ∈ t
    · exact ⟨x,_,List.Perm.cons _ (List.perm_cons_erase p)⟩
    obtain ⟨a,l,q⟩ := ih (fun d => e (List.nodup_cons.mpr ⟨p,d⟩))
    exact ⟨a,x::l,(List.Perm.cons x q).trans
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))⟩


theorem splitIndex (n) {l} (c : clean l)
    (e : boundary (index n) (l.map flip) = boundary (index n) l) :
    (index (n+1) l ^^ index (n+1) (l.map flip)) = boundary (index n) l := by
  by_cases t : l = []
  · subst l;rw [List.map_nil,boundary,Bool.xor_self]
  rw [index,index,e,propext (sign t c)]
  by_cases a : begins l <;> simp [a]

theorem antipodal (n) {l} (c : clean l) :
    (index (n+1) l ^^ index (n+1) (l.map flip)) = boundary (index n) l := by
  apply splitIndex _ c
  induction n generalizing l with
  | zero =>
    rw [transform]
    apply Classical.byContradiction
    intro g
    obtain ⟨t,_,q⟩ := face g
    exact q (by simp [index])
  | succ n ih =>
    have e : boundary (fun t => index (n+1) t ^^ index (n+1) (t.map flip)) l =
        boundary (boundary (index n)) l := by
      apply Classical.byContradiction
      intro g
      obtain ⟨t,p,q⟩ := face g
      have h : clean t := fun a u b v => c a (p.subset u) b (p.subset v)
      exact q (splitIndex n h (ih h))
    rw [distribute,twice] at e
    rw [transform]
    simp at e
    exact e.symm

end Octahedron

end
end TreeColors
