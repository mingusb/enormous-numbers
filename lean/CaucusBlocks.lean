import CaucusUpper

namespace Caucus
open Classical
noncomputable section

def block (i j : Nat) := i/3 = j/3
def roster (n : Nat) := List.range (3*n)
def add (n i : Nat) (s : Committee) : Committee :=
  fun j => if j < 3*n then s j else j = 3*n+i
def grow (n : Nat) (l : List Committee) :=
  l.map (add n 0) ++ l.map (add n 1) ++ l.map (add n 2)
def choices : Nat → List Committee
  | 0 => [fun _ => False]
  | n+1 => grow n (choices n)

variable {n i j : Nat} {s t : Committee}

theorem listed : i ∈ roster n ↔ i < 3*n := List.mem_range

theorem full.added (h : full block (roster n) s) (a : i < 3) :
    full block (roster (n+1)) (add n i s) := by
  constructor
  · intro x u y v f g w
    unfold add at f g
    unfold block at w
    split at f <;> split at g
    · exact h.1 x (listed.mpr (by omega)) y (listed.mpr (by omega)) f g w
    all_goals omega
  intro x u
  have z := listed.mp u
  by_cases b : x < 3*n
  · obtain ⟨y,c,d,e⟩ := h.2 x (listed.mpr b)
    have := listed.mp c
    exact ⟨y,listed.mpr (by omega),d,by simpa [add,this]⟩
  exact ⟨3*n+i,listed.mpr (by omega),by unfold block; omega,by simp [add,show ¬3*n+i < 3*n by omega]⟩

theorem inherited (h : distinct (roster n) s t) :
    distinct (roster (n+1)) (add n i s) (add n i t) := by
  intro e
  apply h
  intro x u
  have := listed.mp u
  simpa [add,this] using e x (listed.mpr (by omega))

theorem changed (a : i < 3) (h : i ≠ j) :
    distinct (roster (n+1)) (add n i s) (add n j t) := by
  intro e
  have z := e (3*n+i) (listed.mpr (by omega))
  simp [add,h,show ¬3*n+i < 3*n by omega] at z

theorem mapped {l : List Committee} (h : l.Pairwise (distinct (roster n))) (i : Nat) :
    (l.map (add n i)).Pairwise (distinct (roster (n+1))) :=
  List.pairwise_map.mpr (h.imp fun v => inherited v)

theorem pair (l : List Committee) (a : i < 3) (h : i ≠ j) :
    ∀ s ∈ l.map (add n i), ∀ t ∈ l.map (add n j), distinct (roster (n+1)) s t := by
  intro s u t v
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp u
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp v
  exact changed a h

theorem packed (n : Nat) : family block (roster n) (choices n) := by
  induction n with
  | zero => simp [choices,family,full,roster]
  | succ n ih =>
    rw [choices,grow]
    constructor
    · intro s h
      have ok (i : Nat) (a : i < 3) (b : s ∈ (choices n).map (add n i)) :
          full block (roster (n+1)) s := by
        obtain ⟨x,u,rfl⟩ := List.mem_map.mp b
        exact (ih.1 x u).added a
      simp only [List.mem_append] at h
      rcases h with (u|u)|u
      · exact ok 0 (by decide) u
      · exact ok 1 (by decide) u
      exact ok 2 (by decide) u
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨mapped ih.2 _,mapped ih.2 _,pair _ (by decide) (by decide)⟩,
      mapped ih.2 _,?_⟩
    intro s h
    rcases List.mem_append.mp h with u|u
    · exact pair _ (by decide) (by decide) _ u
    exact pair _ (by decide) (by decide) _ u

theorem count (n : Nat) : (choices n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choices,grow,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem exactMaximum (n : Nat) : maximum (3*n) = 3^n := by
  have a : possible (3*n) (3^n) :=
    ⟨roster n,block,choices n,List.length_range,List.nodup_range,
      ⟨fun _ => rfl,fun _ _ h => Eq.symm h⟩,packed n,count n⟩
  have b : ∀ j, possible (3*n) j → j ≤ 3^n := by
    rintro _ ⟨v,r,l,p,_,g,h,rfl⟩
    have z := upper v g h
    rw [p,Nat.mul_comm 3,Nat.pow_mul] at z
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp z
  unfold maximum
  have e : ∃ k, possible (3*n) k ∧ ∀ j, possible (3*n) j → j ≤ k := ⟨_,a,b⟩
  rw [dite_eq_left e]
  exact Nat.le_antisymm (b _ (choose_spec e).1) ((choose_spec e).2 _ a)

end
end Caucus
