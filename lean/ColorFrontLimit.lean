import ColorFront

namespace TreeColors
open Classical
noncomputable section
namespace Front
open Ramsey

def last (w : List Nat) := w.getD (w.length-1) 0
def display (X : Nat → Paint) : Paint := fun w => X (last w) w
def piece (i) (C : Paint) := clip (tuples (i+1) i) C

def Prefix (n N) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < n) ∧ X i = piece i C) ∧
    ¬Found n N (display X)

theorem edge (w) : last (sample block w) = w (reach block w 0 - 1) := by
  unfold last sample
  rw [lengthChunk,endChunk (reads w 0)]

theorem menus (n) : Menus (Prefix n) := by
  constructor
  · intro k m x y le e t
    constructor
    · intro i l
      rw [← e i l]
      exact t.1 i (by omega)
    rintro ⟨f,a,h,l,c,g⟩
    apply t.2
    refine ⟨f,a,h,Nat.lt_of_lt_of_le l le,c,?_⟩
    intro z u b
    have r : last (sample block (f ∘ z)) < k := by
      rw [edge]
      exact Nat.lt_of_le_of_lt (weak a (by omega)) l
    unfold display
    rw [e _ r]
    exact g z u b
  intro i
  obtain ⟨L,h⟩ := tables (tuples (i+1) i) n
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,b,e⟩ := p.1 i l
  rw [e]; exact h _ b

theorem order {f} (p : Increases f) (i) : f 0 + i ≤ f i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (p (Nat.lt_succ_self _))

theorem fits {x : Rate} (h : Increases x) :
    sample block x ∈ tuples (last (sample block x)+1) (last (sample block x)) := by
  rw [edge]
  apply wordsMem
  · rw [sample,lengthChunk]
    have v := order h (reach block x 0 - 1)
    omega
  exact fun _ a => List.mem_range.mpr (Nat.lt_succ_of_le (leChunk h _ a))

theorem project {n N} (p : Counter n N) : ∃ X, Prefix n N X := by
  obtain ⟨C,b,v⟩ := p
  let X := fun i => piece i C
  refine ⟨X,fun i _ => ⟨C,b,rfl⟩,?_⟩
  rintro ⟨f,a,h,l,c,g⟩
  apply v
  refine ⟨f,a,h,l,c,?_⟩
  intro z u r
  have t := g z u r
  unfold display X piece clip at t
  rwa [ite_eq_left (fits (compose a u))] at t

theorem exactRun {n} (p : 0 < n) : Peak (Counter n) (run n) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n N := by
    intro u
    have manyX (j : Nat) : ∃ m ≥ j, ∃ X, Prefix n m X := by
      obtain ⟨m,e,q⟩ := u j
      exact ⟨m,e,project q⟩
    obtain ⟨X,h⟩ := compactPlay (menus n) manyX
    have b (w) : display X w < n := by
      obtain ⟨C,c,e⟩ := (h (last w+1)).1 (last w) (Nat.lt_succ_self _)
      unfold display
      rw [e]
      unfold piece clip;split
      · exact c _
      exact p
    let s : Stream := ⟨fun i => n+i,fun _ _ l => Nat.add_lt_add_left l _⟩
    obtain ⟨g,a,c,v⟩ := infinite block n _ b s
    let f := s.val ∘ g
    exact (h (f (length n f-1)+1)).2 ⟨f,compose s.property a,Nat.le_add_right ..,
      Nat.lt_succ_self _,c,fun _ r _ => v _ r⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => p,fun ⟨_,_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

end Front

end
end TreeColors
