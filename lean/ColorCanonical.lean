import ColorOrderScale

/-! A finite canonical Ramsey threshold. Any number of labels is
allowed. Equality of labels must come to mean agreement in exactly
a fixed set of positions. -/
namespace TreeColors
open Classical
noncomputable section
namespace KeySet
open Ramsey

def Label (r : Nat) (C : Paint) (f : Rate) := C (chunk r f)

def Rule (r : Nat) (C : Paint) (f : Rate) (I : Nat → Prop) (x y : Rate) :=
  (Label r C (f ∘ x) = Label r C (f ∘ y)) ↔
    ∀ i, i < r → I i → x i = y i

def Found (n r N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ f (demand n r f - 1) < N ∧
    ∃ I, ∀ x y, Increases x → Increases y →
      x (r-1) < demand n r f → y (r-1) < demand n r f → Rule r C f I x y

def Counter (n r N : Nat) := ∃ C, ¬Found n r N C
def run (n r : Nat) := peak (Counter n r)

end KeySet

def twentySeventhEntry := KeySet.run twentySixthEntry twentySixthEntry

namespace KeySet
open Ramsey

/-- Cover a finite list, including duplicates, by the first positions
of an increasing stream. -/
theorem cover (l : List Nat) :
    ∃ f, Increases f ∧ ∀ a ∈ l, ∃ i < l.length, f i = a := by
  induction l with
  | nil => exact ⟨id,increasingId,fun _ p => by cases p⟩
  | cons a l ih =>
    obtain ⟨f,p,e⟩ := ih
    by_cases d : ∃ i < l.length, f i = a
    · obtain ⟨i,t,rfl⟩ := d
      refine ⟨f,p,List.forall_mem_cons.mpr ⟨⟨i,Nat.lt_succ_of_lt t,rfl⟩,?_⟩⟩
      intro b m
      obtain ⟨j,u,g⟩ := e _ m
      exact ⟨j,Nat.lt_succ_of_lt u,g⟩
    obtain ⟨k,w,b⟩ := naturalsLeast (fun i => i = l.length ∨ a ≤ f i)
      ⟨l.length,.inl rfl⟩
    have m : k ≤ l.length := b _ (.inl rfl)
    have lo (i : Nat) (t : i < k) : f i < a :=
      Nat.lt_of_not_ge (fun z => Nat.not_le_of_lt t (b i (.inr z)))
    have hi (t : k < l.length) : a < f k :=
      Nat.lt_of_le_of_ne (w.resolve_left (by omega)) (fun z => d ⟨k,t,z.symm⟩)
    let g := fun i => if i < k then f i else if i = k then a
      else if k < l.length then f (i-1) else a+(i-k)
    have inc : Increases g := by
      apply increasesOfStep
      intro i
      unfold g
      by_cases u : i+1 < k
      · rw [ite_eq_left u,ite_eq_left (show i < k by omega)]
        exact p (Nat.lt_succ_self _)
      by_cases v : i+1 = k
      · rw [ite_eq_right u,ite_eq_left v,ite_eq_left (show i < k by omega)]
        exact lo _ (by omega)
      rw [ite_eq_right u,ite_eq_right v,ite_eq_right (by omega : ¬i < k)]
      by_cases t : i = k
      · subst i
        rw [ite_eq_left rfl]
        split
        · exact hi (by omega)
        omega
      rw [ite_eq_right t]
      by_cases s : k < l.length
      · rw [ite_eq_left s,ite_eq_left s]
        exact p (by omega)
      rw [ite_eq_right s,ite_eq_right s]
      omega
    refine ⟨g,inc,List.forall_mem_cons.mpr ⟨⟨k,Nat.lt_succ_of_le m,by simp [g]⟩,?_⟩⟩
    intro y h
    obtain ⟨i,l,rfl⟩ := e _ h
    by_cases u : i < k
    · exact ⟨i,Nat.lt_succ_of_lt l,ite_eq_left u⟩
    exact ⟨i+1,Nat.succ_lt_succ l,by simp [g,show ¬i+1<k by omega,show i+1 ≠ k by omega,
      show k < _ by exact Nat.lt_of_le_of_lt (Nat.le_of_not_lt u) l]⟩

theorem stable {A : Type} (test : A → Paint) (b : ∀ a z, test a z < 2) (k)
    (l : List A) :
    ∃ f, Increases f ∧ ∀ a ∈ l, ∀ x y, Increases x → Increases y →
      test a (chunk k (f ∘ x)) = test a (chunk k (f ∘ y)) := by
  induction l with
  | nil => exact ⟨id,increasingId,fun _ p => by cases p⟩
  | cons a l ih =>
    obtain ⟨g,h,u⟩ := ih
    obtain ⟨v,p,c,e⟩ := Ramsey.infinite k 2 (fun w => test a (w.map g)) (fun _ => b _ _)
    refine ⟨g ∘ v,compose h p,?_⟩
    intro t m x y s r
    rcases List.mem_cons.mp m with rfl|m
    · have a := (e x s).trans (e y r).symm
      rw [mapChunk,mapChunk] at a
      exact a
    exact u _ m _ _ (compose p s) (compose p r)

abbrev Mask := List Nat × List Nat

def test (C : Paint) (a : Mask) (z : List Nat) :=
  let read := fun i => z.getD i 0
  if C (a.1.map read) = C (a.2.map read) then 1 else 0

theorem atIndex {k i : Nat} (f : Rate) (l : i < k) : (chunk k f).getD i 0 = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [chunk,List.getD_cons_succ]
      exact ih _ (by omega)

theorem positions {l : List Nat} {f : Rate} {m : Nat}
    (b : ∀ a ∈ l, ∃ i < m, f i = a) :
    ∃ w : List Nat, w.length = l.length ∧ (∀ i ∈ w, i < m) ∧ w.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl,fun _ h => (by cases h),rfl⟩
  | cons a l ih =>
    obtain ⟨i,t,rfl⟩ := b _ List.mem_cons_self
    obtain ⟨w,e,h,rfl⟩ := ih (fun _ m => b _ (List.mem_cons_of_mem _ m))
    exact ⟨i::w,by simp,List.forall_mem_cons.mpr ⟨t,h⟩,rfl⟩

theorem recover {k : Nat} {w : List Nat} (a : ∀ i ∈ w, i < k) (x f : Rate) :
    w.map (fun i => (chunk k (f ∘ x)).getD i 0) = (w.map x).map f := by
  rw [List.map_map]
  exact List.map_congr_left (fun i e => atIndex _ (a i e))

def Stable (D : Rate → Nat) :=
  ∀ x y g, Increases g → (D (g ∘ x) = D (g ∘ y) ↔ D x = D y)

theorem thin (r : Nat) (C : Paint) :
    ∃ f, Increases f ∧ Stable (fun x => Label r C (f ∘ x)) := by
  let L := words (List.range (r+r)) r
  obtain ⟨f,p,h⟩ := stable (test C) (fun _ _ => by unfold test;dsimp only;split <;> decide)
    (r+r) (Duet.pairs L)
  refine ⟨f,p,?_⟩
  intro x y g inc
  obtain ⟨z,t,e⟩ := cover (chunk r x ++ chunk r y)
  rw [List.length_append,lengthChunk,lengthChunk] at e
  obtain ⟨u,a,b,c⟩ := positions (l:=chunk r x) (fun _ m => e _ (List.mem_append_left _ m))
  obtain ⟨v,d,q,w⟩ := positions (l:=chunk r y) (fun _ m => e _ (List.mem_append_right _ m))
  have left : u ∈ L := wordsMem (Nat.le_of_eq (a.trans (lengthChunk _ _)))
    (fun _ m => List.mem_range.mpr (b _ m))
  have right : v ∈ L := wordsMem (Nat.le_of_eq (d.trans (lengthChunk _ _)))
    (fun _ m => List.mem_range.mpr (q _ m))
  have s := h _ (Duet.pair left right) _ _ (compose inc t) t
  have eq (k : List Nat) : k.map (g ∘ z) = (k.map z).map g := List.map_map.symm
  simp only [test,recover b,recover q,eq,c,w,mapChunk] at s
  change (Label r C (f ∘ g ∘ x) = Label r C (f ∘ g ∘ y)) ↔ _
  unfold Label
  split at s <;> split at s <;> simp_all only [iff_self,reduceCtorEq]

end KeySet

end
end TreeColors
