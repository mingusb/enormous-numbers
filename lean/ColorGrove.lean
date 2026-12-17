import ColorBranch

namespace TreeColors
open Classical
noncomputable section
namespace Grove
open Alphabet Ramsey

def Found (n N : Nat) (C : Paint) :=
  ∃ w v, Tree n w v ∧ n ≤ w.length ∧
    depth w v (Front.length n (depth w v)) < N ∧
    ∃ c, ∀ j, j ≤ Front.length n (depth w v) → ∀ f : Rate,
      (∀ i, i < j → f i < n) → C (level n w v f j) = c
def Counter (n N : Nat) := ∃ C, (∀ w, C w < n) ∧ ¬Found n N C
def run (n : Nat) := peak (Counter n)

end Grove

def thirtySecondEntry := Grove.run thirtyFirstEntry

namespace Grove
open Alphabet Ramsey

def display (X : Nat → Paint) : Paint := fun w => X w.length w
def Prefix (n N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < n) ∧ X i = clip (menu n i) C) ∧
    ¬Found n N (display X)

theorem menus (n) : Menus (Prefix n) := by
  constructor
  · intro k m x y le e p
    constructor
    · intro i h
      rw [← e _ h]
      exact p.1 i (by omega)
    rintro ⟨w,v,k',u,s,c,t⟩
    apply p.2
    refine ⟨w,v,k',u,Nat.lt_of_lt_of_le s le,c,?_⟩
    intro j z f g
    have l := Nat.lt_of_le_of_lt (weak k'.inc z) s
    unfold display
    rw [e _ ((lengths _ _ _ f j).symm ▸ l : (level n w v f j).length < k)]
    exact t _ z _ g
  intro i
  obtain ⟨L,t⟩ := tables (menu n i) n
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,b,e⟩ := p.1 i l
  rw [e];exact t C b

theorem exactRun {n} (h : 0 < n) : Peak (Counter n) (run n) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Prefix n m X := by
      obtain ⟨m,a,C,b,t⟩ := u j
      refine ⟨m,a,fun i => clip (menu n i) C,fun _ _ => ⟨C,b,rfl⟩,?_⟩
      rintro ⟨w,v,k,g,e,c,y⟩
      apply t
      refine ⟨w,v,k,g,e,c,?_⟩
      intro r l f d
      have p := y r l f d
      simp only [display,clip] at p
      rwa [ite_eq_left (has (sound k r d) (Nat.le_refl _))] at p
    obtain ⟨X,H⟩ := compactPlay (menus n) many
    have b (w) : display X w < n := by
      obtain ⟨C,t,e⟩ := (H (w.length+1)).1 w.length (Nat.lt_succ_self _)
      unfold display
      rw [e]
      unfold clip;split
      · exact t _
      exact h
    let s := List.replicate n 0
    obtain ⟨w,v,k,c,t⟩ := infinite n (fun w => display X (s++w))
      (List.range n) (fun _ => List.mem_range.mpr (b _))
    let f := depth (s++w) v
    apply (H (f (Front.length n f)+1)).2
    refine ⟨s++w,v,⟨join (zeros h _) k.1,k.2⟩,by simp [s],Nat.lt_succ_self _,c,?_⟩
    intro j _ z g
    rw [leftPad]
    exact t _ z g
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => h,fun ⟨_,_,_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

open Front PlotScale

theorem endpoint {n f} (h : 4 ≤ n) (l : Increases f) (s : n ≤ f 0)
    (p : tint n (f 0) = tint n (f (Front.pivot n f))) :
    speed (speed (gain n)) ≤ f (Front.length n f) := by
  have v : 4 ≤ gain n := Nat.le_trans h (cutUp h n)
  have b := high h l s p
  apply Nat.le_trans _ (order l _)
  unfold Front.length
  rw [many,chain,many,chain]
  have z := second l (Nat.le_refl _) _ _ v b
  exact (second l (Nat.le_refl _) _ _ (Nat.le_trans v (Nat.le_of_lt z.1)) z.2).2

theorem long {n} (h : 4 ≤ n) : speed (speed (gain n)) ≤ run n := by
  apply (exactRun (by omega : 0 < n)).2
  refine ⟨fun w => tint n w.length,fun _ => (chosen h _).1.1,?_⟩
  rintro ⟨w,v,k,b,t,c,u⟩
  let f := depth w v
  have a : ∀ j, j ≤ Front.length n f → tint n (f j) = c := by
    intro j m
    have e : tint n (level n w v (fun _ => 0) j).length = c :=
      u j m (fun _ => 0) (by intros;omega)
    rwa [lengths] at e
  have j : Front.pivot n f ≤ Front.length n f := by
    unfold Front.length Front.pivot
    rw [many,chain,many,chain]
    exact Nat.le_trans (Front.later ..) (Front.later ..)
  exact Nat.not_lt_of_le (endpoint h k.inc b
    ((a 0 (Nat.zero_le _)).trans (a _ j).symm)) t

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (gain n) n < run n := by
  have t : n ≤ gain n := cutUp h n
  have v : 4 ≤ gain n := by omega
  have a : repeatOp unit (gain n) n ≤ speed (gain n) :=
    Nat.le_trans (iterMono h t _)
      (Stair.higher (r:=1) v (by omega : 1 ≤ gain n))
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt a
    (Stair.grows _ _ (Nat.le_trans v (Nat.le_of_lt (Stair.grows _ _ v))))) (long h)

end Grove

theorem thirtyFirstLarge : 256 ≤ thirtyFirstEntry :=
  Nat.le_trans thirtiethLarge (Nat.le_of_lt thirtyFirstWins)

namespace PlotScale
theorem thirtySecondJump : repeatOp unit (Front.gain thirtyFirstEntry) thirtyFirstEntry < thirtySecondEntry :=
  Grove.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtyFirstLarge)
end PlotScale

theorem thirtySecondWins : thirtyFirstEntry < thirtySecondEntry := by
  have h : 4 ≤ thirtyFirstEntry := Nat.le_trans (by decide) thirtyFirstLarge
  have s : thirtyFirstEntry ≤ Front.gain thirtyFirstEntry := Front.cutUp h thirtyFirstEntry
  exact Nat.lt_trans (PlotScale.steps h (by omega : 0 < Front.gain thirtyFirstEntry))
    PlotScale.thirtySecondJump

end
end TreeColors
