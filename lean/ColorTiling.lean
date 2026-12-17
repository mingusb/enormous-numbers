import ColorOverlap

namespace TreeColors
noncomputable section
namespace Mosaic
open Cells Cell Rewrite Classical

theorem color {A : Type} {a : A} {L} (h : a ∈ L) (b : Bool) :
    (a,b) ∈ edges L := by
  cases b <;> exact List.mem_flatMap.mpr ⟨_,h,by simp⟩

theorem enough {n R a b c d x y z t}
    (l : a ∈ alphabet n) (m : b ∈ alphabet n)
    (r : c ∈ alphabet n) (f : d ∈ alphabet n)
    (e : R (a,b,c) = d) (v : bit x + bit z = bit y + 2 * bit t) :
    (((a,b,x),(b,c,y)),(b,z),(d,t)) ∈ tiles n R := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨_,Duet.pair (color (Duet.pair l m) x)
    (color (Duet.pair m r) y),List.mem_map.mpr ⟨_,
      Duet.pair (color m z) (color f t),rfl⟩⟩,?_⟩
  exact decide_eq_true (show Accept R _ from ⟨rfl,rfl,e,v⟩)

variable {n : Nat} {R : Rule} {s : Tape}

theorem history (b : Budget n R s) (j : Nat) (i : Int) :
    repeatOp (tick R) j s i ∈ alphabet n ∧
    (i < -1 - j ∨ (n : Int)+j < i → repeatOp (tick R) j s i = blank) := by
  induction j generalizing i with
  | zero =>
    by_cases q : i ∈ sites n
    · refine ⟨(b.2.2 _).1 q,fun d => ?_⟩
      rcases List.mem_cons.mp q with rfl|m
      · omega
      obtain ⟨k,u,rfl⟩ := List.mem_map.mp m
      have := List.mem_range.mp u
      change (k:Int) < -1 - 0 ∨ (n : Int) + 0 < (k:Int) at d
      omega
    have z := (b.2.2 i).2 q
    exact ⟨by rw [repeatOp,z]; exact List.mem_cons_self,fun _ => z⟩
  | succ j ih =>
    have u := ih (i-1)
    have v := ih i
    have w := ih (i+1)
    exact ⟨(b.2.1 _).1 (Vanish.triple u.1 v.1 w.1),fun d => by
      rw [repeatOp,tick,u.2 (by omega),v.2 (by omega),w.2 (by omega),b.1]⟩

def posts (R : Rule) (s : Tape) (l : Int) : Rails := fun i j =>
  let v := repeatOp (tick R) j s
  (v (i-1),v i,digit (i-l).toNat j)
def runs (R : Rule) (s : Tape) (l : Int) : Boards := fun i j =>
  (repeatOp (tick R) j s i,carry (i-l).toNat j)

theorem existsGrid {k} (b : Budget n R s) (e : Path (Move R) k s dead) (a : 0 < k) :
    ∃ w, Possible n (tiles n R) s w := by
  let l : Int := -3-k
  let w := (n+2*k+7) * 2^k
  have t : n+2*k+7 ≤ w := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  refine ⟨w,k,l,posts R s l,runs R s l,a,by unfold l;omega,by unfold l;omega,
      fun j q => ?_,fun i _ _ => ?_,fun i _ _ => ?_,fun i j u _ _ => ?_⟩
  · have ll : l < -1-(j:Int) := by unfold l;omega
    have rr : (n:Int)+j < l+w-1 := by unfold l;omega
    unfold posts
    dsimp only
    rw [(history b j (l-1)).2 (by omega),(history b j l).2 (by omega),
      (history b j (l+w-1)).2 (by omega),(history b j (l+w)).2 (by omega),
      show (l-l).toNat = 0 by omega,firstDigit,show (l+w-l).toNat = w by omega,
      cycleEnd (n+2*k+7) k j q]
    exact ⟨rfl,rfl⟩
  · simp [runs,carry,quotient,repeatOp]
  · rw [runs,follows e];rfl
  · unfold atSq posts runs
    dsimp only
    rw [show i+1-1=i by omega,show (i+1-l).toNat = (i-l).toNat+1 by omega]
    exact enough (history b j (i-1)).1 (history b j i).1 (history b j (i+1)).1
      (history b (j+1) i).1 rfl (column _ _)

theorem lower (n : Nat) : 2^Cells.run n ≤ width n := by
  obtain ⟨R,s,b,e⟩ := (Cells.attained n).1
  obtain ⟨w,q,m⟩ := naturalsLeast (Possible n (tiles n R) s)
    (existsGrid b e (Nat.lt_of_le_of_lt (Nat.zero_le _) (duration n)))
  have f : First n (tiles n R) s w := ⟨legal n R,b.2.2,q,m⟩
  have upper := (attained ⟨_,_,_,f⟩).2 w ⟨_,_,f⟩
  obtain ⟨h,l,X,Y,g⟩ := q
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (wait e (replay g b)))
    (Nat.le_trans (wide g) upper)

end Mosaic

theorem thirtiethLarge : 256 ≤ thirtiethEntry :=
  Nat.le_trans twentyNinthLarge (Nat.le_of_lt thirtiethWins)

namespace PlotScale
theorem thirtyFirstJump : unit thirtiethEntry < thirtyFirstEntry := by
  have a := Cells.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtiethLarge)
  exact Nat.lt_of_lt_of_le (Nat.lt_trans a (Nat.lt_two_pow_self))
    (Mosaic.lower _)
end PlotScale

theorem thirtyFirstWins : thirtiethEntry < thirtyFirstEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtiethLarge)) PlotScale.thirtyFirstJump

end
end TreeColors
