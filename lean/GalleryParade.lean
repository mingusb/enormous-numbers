import GalleryGrid

/-! Each row of the diagram becomes a decreasing block. Every score
in one block is smaller than every score in every later block. -/

namespace Galleries
open Classical
noncomputable section

def readAt (l : List Cell) (i : Nat) : Cell :=
  if h : i < l.length then l[i] else (0,0)

def grade (t : Nat) (a : Cell) := t*a.1 + (t-1-a.2)
def parade (t : Nat) (l : List Cell) : Score := fun i => grade t (readAt l i)

variable {l : List Cell} {i j k n t : Nat} {B : Board}

theorem inside (u : i < l.length) : readAt l i ∈ l := by
  rw [readAt,dite_eq_left u]
  exact List.getElem_mem _

theorem block {a b : Cell} (u : a.1 < b.1) (x : a.2 < t) : grade t a < grade t b := by
  have w := Nat.mul_le_mul_left t u
  rw [Nat.mul_succ] at w
  unfold grade
  omega

theorem sorted (p : l.Pairwise before) (w : ∀ c ∈ l, c.2 < t)
    (h : i < j) (u : j < l.length) :
    ((readAt l i).1 < (readAt l j).1 ∧ parade t l i < parade t l j) ∨
    ((readAt l i).2 < (readAt l j).2 ∧ parade t l j < parade t l i) := by
  have v := Nat.lt_trans h u
  have x := w _ (inside v)
  have b : before (readAt l i) (readAt l j) := by
    rw [readAt,dite_eq_left v,readAt,dite_eq_left u]
    exact List.pairwise_iff_getElem.mp p _ _ v u h
  rcases b with b|⟨e,a⟩
  · exact Or.inl ⟨b,block b x⟩
  have y := w _ (inside u)
  right
  refine ⟨a,?_⟩
  unfold parade grade
  rw [e]
  omega

theorem lengthBy {f : Score} {g : Nat → Nat} {r : Nat → Nat → Prop}
    (u : ∀ i j, i < j → j < n → r (f i) (f j) → g i < g j)
    (h : path f r i k) (v : i < n) : k ≤ g i := by
  induction h with
  | start => exact Nat.zero_le _
  | step _ e a ih => exact Nat.lt_of_le_of_lt (ih (Nat.lt_trans e v)) (u _ _ e v a)

theorem deal (p : l.Pairwise before) (w : ∀ c ∈ l, c.2 < t)
    (d : lower B) (m : ∀ c ∈ l, B c) : play B (parade t l) l.length := by
  constructor
  · intro i j h u
    rcases sorted p w h u with ⟨_,e⟩|⟨_,e⟩
    · exact Nat.ne_of_lt e
    exact Nat.ne_of_gt e
  intro i v a b g f
  have left : a ≤ (readAt l i).1 := by
    apply lengthBy (g:=fun j => (readAt l j).1) _ g v
    intro j k u y z
    rcases sorted p w u y with ⟨e,_⟩|⟨_,e⟩
    · exact e
    exact False.elim (Nat.lt_asymm e z)
  have right : b ≤ (readAt l i).2 := by
    apply lengthBy (g:=fun j => (readAt l j).2) _ f v
    intro j k u y z
    rcases sorted p w u y with ⟨_,e⟩|⟨e,_⟩
    · exact False.elim (Nat.lt_asymm e z)
    exact e
  exact d (m _ (inside v)) left right

theorem area {l : List Cell} (a : diagram B) (s : lists B l) : attained B l.length := by
  refine ⟨?_,fun _ _ p => upper s p⟩
  obtain ⟨t,h⟩ := a.2
  have e := seated h
  have eq : l.length = (layout B t).length := Nat.le_antisymm
    (s.1.length_le_of_subset fun {c} b => (e.2 c).mpr ((s.2 c).mp b))
    (e.1.length_le_of_subset fun {c} b => (s.2 c).mpr ((e.2 c).mp b))
  rw [eq]
  exact ⟨_,deal ((ordered t).filter _) (fun c b => (h c ((e.2 c).mp b)).2)
    a.1 (fun c b => (e.2 c).mp b)⟩

end
end Galleries
