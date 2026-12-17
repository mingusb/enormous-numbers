import ColorDuet

/-! A finite palette of bracket tiles with a forced, very long solution.
The value below describes stack contents during the proof only. -/
namespace TreeColors
noncomputable section
namespace Duet.Engine
open Rewrite

def q (n : Nat) : Nat → Rate
  | 0 => fun b => n + b
  | k+1 => fun b => repeatOp (q n k) b 1

def Reaches (n : Nat) (a b : Board) := ∃ m, Path (Move (tiles n)) m a b

theorem next {n a b c} (p : Move (tiles n) a b) (h : Reaches n b c) :
    Reaches n a c := by
  obtain ⟨m,t⟩ := h
  exact ⟨m+1,.via p t⟩

theorem after {n a b c} (u : Reaches n a b) (v : Reaches n b c) : Reaches n a c := by
  obtain ⟨i,p⟩ := u
  obtain ⟨j,t⟩ := v
  exact ⟨_,chain p t⟩

theorem padded (n b : Nat) : ones (n+b) ++ emptyStack = ones n ++ (ones b ++ emptyStack) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [ones,List.replicate_succ,List.cons_append] at ih ⊢
    exact congrArg (List.cons 1) ih

theorem play {n} (k) (h : k < n) (b : Nat) (s : Word) :
    Reaches n (config ((k+1)::s) b) (config s (q n k b)) := by
  induction k generalizing b s with
  | zero =>
    refine ⟨1,.via (b:=config s (q n 0 b)) ?_ .stay⟩
    exact ⟨pushMany n,by simp [tiles],⟨s++emptyStack,rfl,rfl⟩,
      ⟨ones b++emptyStack,rfl,padded n b⟩⟩
  | succ k ih =>
    induction b generalizing s with
    | zero =>
      refine ⟨1,.via (b:=config s 1) ?_ .stay⟩
      have t : k < n-1 := by omega
      exact ⟨stop k,List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨k,List.mem_range.mpr t,rfl⟩)),⟨s++emptyStack,rfl,rfl⟩,⟨[],rfl,rfl⟩⟩
    | succ b bh =>
      have t : k < n-1 := by omega
      have p : Move (tiles n) (config ((k+2)::s) (b+1)) (config ((k+2)::(k+1)::s) b) :=
        ⟨recur k,List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨k,List.mem_range.mpr t,rfl⟩)),⟨s++emptyStack,rfl,rfl⟩,
          ⟨ones b++emptyStack,by simp [config,ones,List.replicate_succ,recur],rfl⟩⟩
      exact next p (after (bh ((k+1)::s)) (ih (by omega) _ s))

theorem finish (n b : Nat) :
    Path (Move (tiles n)) (b+1) (config [] b) ([],[]) := by
  induction b with
  | zero =>
    exact .via (b:=([],[])) ⟨close,by simp [tiles],⟨[],rfl,rfl⟩,⟨[],rfl,rfl⟩⟩ .stay
  | succ b ih =>
    exact .via ⟨popOne,by simp [tiles],⟨[],rfl,rfl⟩,
      ⟨ones b++emptyStack,by simp [config,ones,List.replicate_succ,popOne],rfl⟩⟩ ih

theorem start (n b : Nat) : q n 1 b = n*b+1 := by
  induction b with
  | zero => simp [q,repeatOp]
  | succ b ih =>
    change q n 0 (q n 1 b) = _
    rw [q,ih,Nat.mul_succ]
    change n + (n*b+1) = n*b+n+1
    omega

theorem dominates (n k b : Nat) (h : 2 ≤ n) : arrows n k b ≤ q n (k+1) b := by
  induction k generalizing b with
  | zero => rw [start]; exact Nat.le_succ _
  | succ k ih =>
    induction b with
    | zero => exact Nat.le_refl _
    | succ b bh =>
      change arrows n k (arrows n (k+1) b) ≤ q n (k+1) (q n (k+2) b)
      exact Nat.le_trans (Ramsey.weak (PlotScale.vertical h k).1 bh) (ih _)

theorem lower {n : Nat} (h : 4 ≤ n) : PlotScale.unit n < longest n := by
  obtain ⟨i,p⟩ := play (n-1) (by omega : n-1 < n) n []
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at p
  have t := chain p (finish n _)
  have f : First n (game n) (i + (q n (n-1) n + 1)) :=
    ⟨size h,t,fun _ w => noShortcut (R:=Move (tiles n)) unique (terminal n) t (convert w)⟩
  have a := (attained n).2 _ ⟨game n,f⟩
  have b := dominates n (n-2) n (by omega)
  rw [show n-2+1 = n-1 by omega] at b
  unfold PlotScale.unit
  omega

end Duet.Engine

theorem thirteenthLarge : 64 ≤ thirteenthEntry :=
  Nat.le_trans twelfthLarge (Nat.le_of_lt thirteenthWins)

namespace PlotScale

theorem fourteenthJump : unit thirteenthEntry < fourteenthEntry :=
  Duet.Engine.lower (Nat.le_trans (by decide : 4 ≤ 64) thirteenthLarge)

end PlotScale

theorem fourteenthWins : thirteenthEntry < fourteenthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 64) thirteenthLarge))
    PlotScale.fourteenthJump

end
end TreeColors
