import ColorSphere

namespace TreeColors
noncomputable section
namespace Channels
open Octahedron

abbrev Paint := List Nat → Nat
def batch (d k : Nat) (l : List Nat) :=
  l.Nodup ∧ k ≤ l.length ∧ ∀ x ∈ l, x < d
def apart (l r : List Nat) := ∀ x ∈ l, x ∉ r
def assigns (d k m : Nat) (C : Paint) :=
  (∀ l, batch d k l → C l < m) ∧
  ∀ l r, batch d k l → batch d k r → apart l r → C l ≠ C r
def count (d k) := minimum (fun m => ∃ C, assigns d k m C)
def price (n) := count (Suite.horizon n) (Suite.horizon n / 3)

end Channels

def fiftySeventhEntry := Channels.price fiftySixthEntry

namespace Channels
open Octahedron

def part (l : Side) (b : Bool) := (l.filter (fun a => a.2 == b)).map Prod.fst
def side (l : Side) : Bool :=
  if (part l true).length > (part l false).length then true
  else if (part l false).length > (part l true).length then false
  else (l.headD (0,false)).2

def label (k : Nat) (C : Paint) (l : Side) : Atom :=
  let b := side l
  let s := part l b
  if k ≤ s.length then (2*(k-1)+C s,b) else (l.length-1,b)

variable {d k m : Nat} {l t : Side} {C : Paint}

theorem pieces (l) : (part l true).length + (part l false).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a,b⟩ := x
    cases b <;> simp [part] at * <;> omega

theorem big (l) : l.length ≤ 2*(part l (side l)).length := by
  have := pieces l
  unfold side
  split
  · omega
  split
  · omega
  cases (l.headD (0,false)).2 <;> omega

theorem switched (l b) : part (l.map Octahedron.flip) (!b) = part l b := by
  unfold part
  rw [List.filter_map,List.map_map]
  have h : ((fun a : Atom => a.2 == (!b)) ∘ Octahedron.flip) = fun a => a.2 == b := by
    funext a;simp [Octahedron.flip];cases a.2 <;> cases b <;> rfl
  rw [h]
  rfl

theorem chooseSide (a l) : side ((a::l).map Octahedron.flip) = !(side (a::l)) := by
  unfold side
  rw [show part ((a::l).map Octahedron.flip) true = part (a::l) false from switched _ false,
    show part ((a::l).map Octahedron.flip) false = part (a::l) true from switched _ true]
  simp only [List.map_cons,List.headD_cons,Octahedron.flip]
  repeat' first | rfl | omega | split

theorem odd (a l) : label k C ((a::l).map Octahedron.flip) = Octahedron.flip (label k C (a::l)) := by
  simp only [label,chooseSide,switched,List.length_map]
  split <;> rfl

theorem contain {x b} : x ∈ part l b ↔ (x,b) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨i,t⟩,r,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,e⟩ := List.mem_filter.mp r
    simp at e
    subst t;exact q
  intro g
  exact List.mem_map.mpr ⟨(x,b),List.mem_filter.mpr ⟨g,by simp⟩,rfl⟩

theorem good (v : valid d l) {b} (p : k ≤ (part l b).length) : batch d k (part l b) :=
  ⟨(List.filter_sublist.map Prod.fst).nodup v.2,p,fun x h => v.1 (x,b) (contain.mp h)⟩

theorem oneSign (h : (l.map Prod.fst).Nodup) {i b c}
    (p : (i,b) ∈ l) (q : (i,c) ∈ l) : b = c := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp p with rfl|p' <;> rcases List.mem_cons.mp q with e|q
    · exact (congrArg Prod.snd e).symm
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,q,rfl⟩))
    · subst a;exact False.elim (h.1 (List.mem_map.mpr ⟨(i,b),p',rfl⟩))
    exact ih h.2 p' q

theorem rule (p : assigns d k m C) : MapRule (label k C) d (2*(k-1)+m) := by
  refine ⟨odd,?_,?_⟩
  · intro a v ne
    simp only [label]
    split
    · rename_i h
      exact Nat.add_lt_add_left (p.1 _ (good v h)) _
    have := big a
    have h : 0 < a.length := List.length_pos_iff.mpr ne
    simp only
    omega
  intro a v t e ne g
  have z := big a
  have y := big t
  have t0 := List.length_pos_iff.mpr ne
  have a0 := e.length_le
  simp only [label] at g ⊢
  by_cases l : k ≤ (part a (side a)).length <;>
    by_cases r : k ≤ (part t (side t)).length <;> simp only [l,r,ite_true,ite_false] at g ⊢
  · have w := Nat.add_left_cancel g
    have eq : side a = side t := by
      apply Classical.byContradiction
      intro h
      apply p.2 _ _ (good v l) (good (portion v e) r) _ w
      intro i f b
      exact h (oneSign v.2 (contain.mp f) (e.subset (contain.mp b)))
    exact Prod.ext g eq
  · omega
  · omega
  obtain rfl := e.eq_of_length (by omega)
  rfl

theorem lower (p : assigns d k m C) : d ≤ 2*(k-1)+m := tucker (rule p)

end Channels

end
end TreeColors
