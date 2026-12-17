import ColorFrame

/-! Extremal width for simultaneous monochromatic fillings. Widths
are strictly below N. The demand depends on the first width. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

open Ramsey

def Large (a n r N : Nat) (C : Paint) :=
  ∃ f, Tower a f ∧ depths f (demand n r (depths f)-1) < N ∧
    ∃ c, ∀ g z, Increases g → g (r-1) < demand n r (depths f) →
      Select a r f g z → C (chunk r z) = c

def Counter (a n r d N : Nat) :=
  ∃ C, (∀ w, C w < d) ∧ ¬Large a n r N C

def run (a n r d : Nat) := peak (Counter a n r d)

end Alphabet

def eighteenthEntry := Alphabet.run seventeenthEntry seventeenthEntry seventeenthEntry seventeenthEntry

namespace Alphabet
open Ramsey

def tuples (a r i : Nat) := words ((menu a i).map encode) r
def see (r : Nat) (X : Nat → Paint) : Paint :=
  fun w => X (lengthOf (w.getD (r-1) 0)) w

def Legal (a n r d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < d) ∧ X i = clip (tuples a r i) C) ∧
    ¬Large a n r N (see r X)

theorem charLen {a r f g z} (t : Tower a f) (m : Select a r f g z) {i}
    (h : i < r) : lengthOf (z i) = depths f (g i) := (spec (t.1 _) (m i h)).1

theorem menus {r} (h : 0 < r) (a n d : Nat) : Menus (Legal a n r d) := by
  constructor
  · intro k m x y le e p
    constructor
    · intro i l
      rw [← e i l]
      exact p.1 i (by omega)
    rintro ⟨f,u,l,c,g⟩
    apply p.2
    refine ⟨f,u,Nat.lt_of_lt_of_le l le,c,?_⟩
    intro v z s b t
    have q : depths f (v (r-1)) < k := Nat.lt_of_le_of_lt (weak u.inc (by omega)) l
    have w : lengthOf ((chunk r z).getD (r-1) 0) < k := by
      rw [endChunk h,charLen u t (by omega : r-1 < r)]
      exact q
    unfold see
    rw [e _ w]
    exact g _ _ s b t
  intro i
  obtain ⟨L,b⟩ := tables (tuples a r i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,c,w⟩ := p.1 i l
  rw [w]
  exact b C c

theorem indexChunk {r z i} (h : i ∈ chunk r z) : ∃ j < r, z j = i := by
  induction r generalizing z with
  | zero => cases h
  | succ r ih =>
    rw [chunk] at h
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨0,Nat.succ_pos _,rfl⟩
    obtain ⟨j,v,q⟩ := ih e
    exact ⟨j+1,Nat.succ_lt_succ v,q⟩

theorem project {a n r d N : Nat} (h : 0 < r) (p : Counter a n r d N) :
    ∃ X, Legal a n r d N X := by
  obtain ⟨C,b,e⟩ := p
  let X := fun i => clip (tuples a r i) C
  refine ⟨X,fun _ _ => ⟨C,b,rfl⟩,?_⟩
  rintro ⟨f,u,l,c,g⟩
  apply e
  refine ⟨f,u,l,c,?_⟩
  intro v z s q t
  have y := g v z s q t
  have m : chunk r z ∈ tuples a r (depths f (v (r-1))) := by
    apply wordsMem (Nat.le_of_eq (lengthChunk _ _))
    intro j w
    obtain ⟨i,k,rfl⟩ := indexChunk w
    obtain ⟨p,rp,eq⟩ := List.mem_map.mp (t i k)
    obtain ⟨o,d⟩ := of_decide_eq_true (List.mem_filter.mp rp).2
    obtain ⟨a',b'⟩ := fits (u.1 _) d o
    exact List.mem_map.mpr ⟨_,has a' (Nat.le_trans (Nat.le_of_eq b')
      (weak u.inc (weak s (by omega : i ≤ r-1)))),eq⟩
  unfold see at y
  rw [endChunk h,charLen u t (by omega : r-1 < r)] at y
  exact (ite_eq_left m).symm.trans y

theorem exactRun {a n r d : Nat} (v : 0 < a) (h : 0 < r) (l : 0 < d) :
    Peak (Counter a n r d) (run a n r d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter a n r d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Legal a n r d m X := by
      obtain ⟨m,e,p⟩ := u j
      exact ⟨m,e,project h p⟩
    obtain ⟨X,p⟩ := compactPlay (menus h a n d) many
    have small (w : List Nat) : see r X w < d := by
      let i := lengthOf (w.getD (r-1) 0)
      obtain ⟨C,c,e⟩ := (p (i+1)).1 i (Nat.lt_succ_self _)
      change X i w < d
      rw [e]
      unfold clip
      split
      · exact c w
      exact l
    obtain ⟨f,o,c,g⟩ := Alphabet.infinite v r d (see r X) small
    exact (p (depths f (demand n r (depths f)-1)+1)).2
      ⟨f,o,Nat.lt_succ_self _,c,fun _ _ s _ b => g _ _ s b⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j w => Nat.le_of_not_ge (fun e => b ⟨j,e,w⟩)
  exact ⟨0,fun _ => 0,fun _ => l,fun ⟨_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

theorem fromRamsey {a n r d} (v : 0 < a) (h : 0 < r) (l : 0 < d) :
    Ramsey.run n r d ≤ run a n r d := by
  obtain ⟨C,c,z⟩ := (Ramsey.exactRun (n:=n) h l).1
  apply (exactRun (n:=n) v h l).2
  refine ⟨fun w => C (w.map lengthOf),fun _ => c _,?_⟩
  rintro ⟨f,o,k,b,t⟩
  apply z
  refine ⟨depths f,o.inc,k,b,?_⟩
  intro g p y
  obtain ⟨w,e⟩ := Classical.axiomOfChoice (fun i => any v (f (g i)))
  have eq : lengthOf ∘ w = depths f ∘ g :=
    funext (fun i => (spec (o.1 _) (e i)).1)
  have u : C ((chunk r w).map lengthOf) = b := t g w p y (fun i _ => e i)
  rwa [mapChunk,eq] at u

theorem extend {a k} {f : Nat → Frame} (h : 0 < k)
    (p : ∀ i, i < k → Fit a (f i)) (r : 0 < (f 0).length)
    (s : ∀ i, i+1 < k → width (f i) < (f (i+1)).length) :
    ∃ t, Tower a t ∧ Agree k t f := by
  let blank : Nat → Frame := fun m => List.replicate m [none]
  have len (m) : (blank m).length = m := List.length_replicate
  have wd (m) : width (blank m) = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show blank (m+1) = [none] :: blank m from List.replicate_succ,widthStep,ih]
      simp [Nat.add_comm]
  let t := fun i => if i < k then f i else blank (width (f (k-1)) + i + 1)
  have g : Agree k t f := fun _ l => ite_eq_left l
  refine ⟨t,⟨?_,by rw [g 0 h]; exact r,?_⟩,g⟩
  · intro i
    unfold t
    split
    · exact p _ ‹_›
    intro l e
    rw [(List.mem_replicate.mp e).2]
    simp [Valid]
  intro i
  by_cases e : i+1 < k
  · rw [g i (by omega),g _ e]
    exact s _ e
  unfold t
  rw [ite_eq_right e,len]
  split
  · rw [show k-1=i by omega]; omega
  rw [wd]
  omega

end Alphabet

theorem seventeenthLarge : 256 ≤ seventeenthEntry :=
  Nat.le_trans sixteenthLarge (Nat.le_of_lt seventeenthWins)

namespace PlotScale

theorem eighteenthJump : unit seventeenthEntry < eighteenthEntry := by
  have h := seventeenthLarge
  have p : 0 < seventeenthEntry := by omega
  exact Nat.lt_of_lt_of_le (Vectors.above _ (by omega : 4 ≤ seventeenthEntry))
    (Nat.le_trans (Ramsey.fromVector p (by omega : 2 ≤ seventeenthEntry))
      (Alphabet.fromRamsey p p p))

end PlotScale

theorem eighteenthWins : seventeenthEntry < eighteenthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 256) seventeenthLarge))
    PlotScale.eighteenthJump

end
end TreeColors
