import ColorReactionScale

/-! Variable words. A line has one or more holes, all filled alike.
A frame concatenates lines with independently chosen letters. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

abbrev Word := List Nat
abbrev Line := List (Option Nat)
abbrev Frame := List Line

def Good (a : Nat) (w : Word) := ∀ x ∈ w, x < a
def Valid (a : Nat) (l : Line) := none ∈ l ∧ ∀ x, some x ∈ l → x < a
def Fit (a : Nat) (s : Frame) := ∀ l ∈ s, Valid a l
def fill (l : Line) (i : Nat) := l.map (fun t => t.getD i)
def width (s : Frame) := s.flatten.length
def spread : Frame → Word → Word
  | l::s,i::w => fill l i ++ spread s w
  | _,_ => []

def menu (a k : Nat) := words (List.range a) k

variable {a k : Nat} {l : Line} {s : Frame} {u v : Word}

theorem join (p : Good a u) (q : Good a v) : Good a (u++v) :=
  fun x m => (List.mem_append.mp m).elim (p x) (q x)

theorem goodFill (b : Valid a l) {i} (h : i < a) : Good a (fill l i) := by
  intro x m
  obtain ⟨_|z,p,rfl⟩ := List.mem_map.mp m
  · exact h
  exact b.2 _ p

theorem widthStep (l : Line) (s) : width (l::s) = l.length + width s := by
  simp [width]

theorem lengthFill (l : Line) (i) : (fill l i).length = l.length :=
  List.length_map _

theorem widthGE (p : Fit a s) : s.length ≤ width s := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons l s ih =>
    have g := List.length_pos_of_mem (p _ List.mem_cons_self).1
    have z := ih (fun x b => p x (List.mem_cons_of_mem _ b))
    rw [List.length_cons,widthStep]
    omega

theorem fits (p : Fit a s) (e : u.length = s.length) (d : Good a u) :
    Good a (spread s u) ∧ (spread s u).length = width s := by
  induction s generalizing u with
  | nil => exact ⟨by simp [Good,spread],rfl⟩
  | cons l s ih =>
    cases u with
    | nil => simp at e
    | cons i w =>
      obtain ⟨g,t⟩ := ih (u:=w) (fun x m => p x (List.mem_cons_of_mem _ m))
        (Nat.succ.inj e) (fun x m => d x (List.mem_cons_of_mem _ m))
      rw [spread]
      exact ⟨join (goodFill (p l List.mem_cons_self) (d _ List.mem_cons_self)) g,
        by rw [List.length_append,lengthFill,t,widthStep]⟩

theorem has (p : Good a u) (h : u.length ≤ k) : u ∈ menu a k :=
  wordsMem h (fun _ b => List.mem_range.mpr (p _ b))

theorem duplicate {X : Type} (L : List X) (f : Nat → X) (b : ∀ i, i ≤ L.length → f i ∈ L) :
    ∃ i j, i < j ∧ j ≤ L.length ∧ f i = f j := by
  apply Classical.byContradiction
  intro d
  let l := (List.range (L.length+1)).map f
  have m : l.Nodup := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp_of_mem (fun _ t p e =>
      d ⟨_,_,p,Nat.le_of_lt_succ (List.mem_range.mp t),e⟩)
  have g : l.length ≤ L.length := m.length_le_of_subset (by
    intro y t
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp t
    exact b _ (Nat.le_of_lt_succ (List.mem_range.mp v)))
  simp [l] at g; omega

def Rule (a : Nat) (f : Nat → Nat) (X : Type) (L : List X) (N : Nat) :=
  ∀ C : Word → X, (∀ w, C w ∈ L) →
    ∃ l, Valid a l ∧ l.length = N ∧ ∀ i, i < a → C (fill l i) = C (fill l (f i))

def freeze (a i : Nat) := if i = a then 0 else i

theorem pairLine (a) (X : Type) (L : List X) : Rule (a+1) (freeze a) X L L.length := by
  intro C b
  let k := L.length
  let w := fun i => List.replicate i 0 ++ List.replicate (k-i) a
  obtain ⟨i,j,u,v,g⟩ := duplicate L (fun t => C (w t)) (fun _ _ => b _)
  let l := List.replicate i (some 0) ++ List.replicate (j-i) none ++
    List.replicate (k-j) (some a)
  have good : Valid (a+1) l := by
    constructor
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega,rfl⟩))
    intro x t
    simp [l,List.mem_replicate] at t
    omega
  have left : fill l a = w i := by
    simp only [fill,l,List.map_append,List.map_replicate,Option.getD_some,Option.getD_none,
      List.append_assoc,List.replicate_append_replicate]
    rw [show j-i+(k-j) = k-i by unfold k; omega]
  have right : fill l 0 = w j := by
    simp only [fill,l,List.map_append,List.map_replicate,Option.getD_some,Option.getD_none,
      List.replicate_append_replicate]
    rw [Nat.add_sub_of_le (Nat.le_of_lt u)]
  refine ⟨l,good,by simp [l,k]; omega,?_⟩
  intro t _
  by_cases e : t = a
  · rw [e,freeze,ite_eq_left rfl,left,right]; exact g
  rw [freeze,ite_eq_right e]

end Alphabet

end
end TreeColors
