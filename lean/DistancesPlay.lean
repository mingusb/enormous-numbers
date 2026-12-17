import DistancesAcross
import RooksGame

namespace Distances
open Classical
noncomputable section

open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}

def parallelAt (m : Nat) (a b : Table) (k : Nat) (s t : Rooks.Table) :=
  ∀ i, i < k → shared m a b (s i) (t i)

variable {k : Nat} {s t : Rooks.Table}

theorem parallelAt.rev (u : parallelAt m a b k s t) : parallelAt m b a k t s :=
  fun i j => (u i j).rev

theorem newHand (q : twin m (h+1) a b) (u : parallelAt m a b k s t) (c : Card) :
    ∃ d i j, twin (m+1) h (extend a i) (extend b j) ∧
      parallelAt (m+1) (extend a i) (extend b j) (k+1) (Rooks.push c s) (Rooks.push d t) := by
  obtain ⟨i,f,r,rfl⟩ := present c
  obtain ⟨j,w⟩ := q.more i
  refine ⟨f j,i,j,w,?_⟩
  intro p l
  cases p with
  | zero => exact shared.new r
  | succ p => exact (u p (Nat.lt_of_succ_lt_succ l)).more

theorem inspected {g} (z : g ∈ Rooks.openings k) (q : twin m (h+1) a b)
    (u : parallelAt m a b k s t) : Rooks.win g s ↔ Rooks.win g t := by
  simp only [Rooks.openings,List.mem_flatMap,List.mem_map,List.mem_range] at z
  obtain ⟨c,r,i,v,j,w,l,d,rfl⟩ := z
  exact (capturedAll r).both q (u _ v) (u _ w) (u _ d)

theorem allGames (n) {g} (z : g ∈ Rooks.stock k n) (v : n < h) (q : twin m h a b)
    (u : parallelAt m a b k s t) : Rooks.win g s ↔ Rooks.win g t := by
  induction n generalizing m h k a b s t g with
  | zero =>
    cases h with
    | zero => omega
    | succ h => exact inspected z q u
  | succ n ih =>
    rw [Rooks.stock] at z
    rcases List.mem_append.mp z with w|w
    · rcases List.mem_append.mp w with r|r
      · exact ih r (by omega) q u
      obtain ⟨i,e,l⟩ := List.mem_flatMap.mp r
      obtain ⟨j,d,rfl⟩ := List.mem_map.mp l
      rw [Rooks.win,Rooks.win,ih e (by omega) q u,ih d (by omega) q u]
    obtain ⟨f,r,rfl⟩ := List.mem_map.mp w
    cases h with
    | zero => omega
    | succ h =>
      constructor
      · rintro ⟨c,j⟩
        obtain ⟨d,_,_,e,b⟩ := newHand q u c
        exact ⟨d,fun g => j ((ih r (by omega) e b).mpr g)⟩
      rintro ⟨c,j⟩
      obtain ⟨d,_,_,e,b⟩ := newHand q.rev u.rev c
      exact ⟨d,fun g => j ((ih r (by omega) e b).mpr g)⟩

end
end Distances
