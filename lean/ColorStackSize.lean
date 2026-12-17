import ColorFiniteDye

namespace TreeColors
open Classical
noncomputable section
namespace Stacks
open Alphabet Ramsey FiniteDye

def span (n : Nat) (x : Nat → Word) := Front.length n (edge ∘ x)

def Found (n N : Nat) (C : Paint) :=
  ∃ x, Chain n n x ∧ edge (x (span n x)) < N ∧
    ∃ c : Rate, ∀ a ∈ hand n x (span n x+1), C a.2 = c a.1

def run (n) := peak (FiniteDye.Bad n (Found n))

end Stacks

def fortyFirstEntry := Stacks.run fortiethEntry

namespace Stacks
open Alphabet Ramsey FiniteDye

theorem exactRun {n} (h : 0 < n) : Peak (FiniteDye.Bad n (Found n)) (run n) := by
  apply eventual h
  · intro C b
    obtain ⟨x,r,c,a⟩ := infinite n n C b
    refine ⟨edge (x (span n x))+1,(hand n x (span n x+1)).map Prod.snd,?_⟩
    intro M s D u
    refine ⟨x,r,s,c,?_⟩
    intro y p
    exact (u y.2 (List.mem_map_of_mem p)).symm.trans (a _ _ p)
  exact ⟨fun _ => 0,fun _ => h,fun ⟨_,_,t,_⟩ => Nat.not_lt_zero _ t⟩

theorem add {k x m a j} (v : a ∈ hand k x m) (l : j ≤ k) :
    (max a.1 j,a.2 ++ slide k j (x m)) ∈ hand k x (m+1) :=
  List.mem_flatMap.mpr ⟨_,v,List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩⟩

theorem keep {k x m a} (v : a ∈ hand k x m) {t} (l : m ≤ t) : a ∈ hand k x t := by
  induction l with
  | refl => exact v
  | step _ ih =>
    simpa [slide] using add ih (Nat.zero_le k)

theorem single {n} (h : 0 < n) (x) {i j} (l : i < j) : (n,x i) ∈ hand n x j := by
  have e : (0,[]) ∈ hand n x i :=
    keep (m:=0) (by simp [hand]) (Nat.zero_le i)
  apply keep (m:=i+1) _ l
  simpa [slide,Nat.ne_of_gt h,repeatOp] using add e (Nat.le_refl n)

theorem ordered {n x} (h : 0 < n) (v : Chain n n x) :
    Increases (edge ∘ x) ∧ n ≤ edge (x 0) := by
  have b (i) := (v i).1.right (by rw [(v i).2];exact h)
  exact ⟨increasesOfStep (fun i => (show edge (x i)+1 ≤ edge (x (i+1)) from b (i+1))),b 0⟩

theorem extent {n} (h : 4 ≤ n) :
    Front.speed (Front.speed (Front.gain n)) ≤ run n := by
  have u : 0 < n := by omega
  apply (exactRun u).2
  refine ⟨fun w => Front.tint n (edge w),fun _ => (Front.chosen h _).1.1,?_⟩
  rintro ⟨x,b,l,c,e⟩
  let f := edge ∘ x
  have t : Front.pivot n f ≤ Front.length n f := by
    unfold Front.length Front.pivot
    rw [Front.many,Front.chain,Front.many,Front.chain]
    exact Nat.le_trans (Front.later ..) (Front.later ..)
  have s (i) (a : i ≤ Front.length n f) : Front.tint n (f i) = c n :=
    e _ (single u x (Nat.lt_succ_of_le a))
  have k := Grove.endpoint h (ordered u b).1 (ordered u b).2
    ((s 0 (Nat.zero_le _)).trans (s _ t).symm)
  exact Nat.not_lt_of_le k l

open PlotScale Front

theorem jump {x n} (h : 4 ≤ n) (l : n ≤ x) : repeatOp unit x n < speed x := by
  have v : 4 ≤ x := by omega
  have b : repeatOp unit x n ≤ Stair.layer 1 x := iterMono h l x
  have t : Stair.layer 1 x < Stair.layer 2 x := by
    change Stair.layer 1 x < repeatOp (Stair.layer 1) x x
    have e : ∀ j, 0 < j → Stair.layer 1 x ≤ repeatOp (Stair.layer 1) j x := by
      rintro (_|j) u
      · omega
      rw [Vectors.turn]
      have r := Stair.grows 1 x v
      exact Nat.le_trans (Nat.le_add_right ..) (Stair.iterUp (Stair.grows 1) (by omega) j)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    exact Nat.lt_of_le_of_lt (e j (by omega))
      (Stair.grows 1 _ (Nat.le_trans v (Nat.le_trans (Nat.le_add_right ..)
        (Stair.iterUp (Stair.grows 1) v j))))
  exact Nat.lt_of_le_of_lt b (Nat.lt_of_lt_of_le t (Stair.higher v (by omega : 2 ≤ x)))

theorem boost {n} (h : 4 ≤ n) : n < speed (gain n) := by
  have b := cutUp h n
  exact Nat.lt_of_le_of_lt b (Stair.grows _ _ (Nat.le_trans h b))

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (speed (gain n)) n < run n :=
  Nat.lt_of_lt_of_le (jump h (Nat.le_of_lt (boost h))) (extent h)

end Stacks

theorem fortiethLarge : 256 ≤ fortiethEntry :=
  Nat.le_trans thirtyNinthLarge (Nat.le_of_lt fortiethWins)

namespace PlotScale
theorem fortyFirstJump : repeatOp unit (Front.speed (Front.gain fortiethEntry)) fortiethEntry < fortyFirstEntry :=
  Stacks.lower (Nat.le_trans (by decide : 4 ≤ 256) fortiethLarge)
end PlotScale

theorem fortyFirstWins : fortiethEntry < fortyFirstEntry := by
  have h : 4 ≤ fortiethEntry := Nat.le_trans (by decide) fortiethLarge
  have s := Stacks.boost h
  exact Nat.lt_trans (PlotScale.steps h (by omega : 0 < Front.speed (Front.gain fortiethEntry)))
    PlotScale.fortyFirstJump

end
end TreeColors
