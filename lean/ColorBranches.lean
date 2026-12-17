import ColorPlans

namespace TreeColors
noncomputable section
namespace Plans
open Vectors

def tree : (d : Nat) → Rate → Plan d
  | 0,x => x 0
  | d+1,x => [(false,tree d x),(true,tree d (fun i => x (2^d+i)))]

theorem fork {A} {R : Rel A} {x y v w} (u : Bool) :
    answer u (tag R) [(false,x),(true,y)] [(false,v),(true,w)] ↔ R x v ∧ R y w := by
  cases u <;> simp [answer,tag]

theorem reflect (d) (u) (x y) : matchesAt d u (tree d x) (tree d y) →
    ∀ i, i < 2^d → x i ≤ y i := by
  induction d generalizing u x y with
  | zero =>
    intro p i a
    have e : i=0 := by rw [Nat.pow_zero] at a;omega
    subst i
    exact p
  | succ d ih =>
    intro p i a
    rw [matchesAt,tree,tree] at p
    obtain ⟨l,r⟩ := (fork _).mp p
    by_cases h : i < 2^d
    · exact ih _ _ _ l i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.pow_succ] at a
    exact ih _ _ _ r j (by omega)

theorem tiny {k} (e : 2 ≤ k) (d) (x : Rate) (a : ∀ i, x i ≤ k) :
    allowed d k (tree d x) := by
  induction d generalizing x with
  | zero => exact a 0
  | succ d ih =>
    rw [allowed,tree]
    refine ⟨by simp,e,?_⟩
    intro b t
    rcases List.mem_cons.mp t with rfl|t
    · exact ih _ a
    obtain rfl := List.mem_singleton.mp t
    exact ih _ (fun i => a _)

def read {r} (x : Vec r) (i : Nat) := if h : i < r then x ⟨i,h⟩ else 0
def pack (d) (S : Stair.Basis (2^d)) : Plan (d+1) :=
  S.map (fun x => (false,tree d (read x)))

theorem cost {k d} {S : Stair.Basis (2^d)} (e : 2 ≤ k) (a : Stair.Small k S) :
    allowed (d+1) k (pack d S) := by
  rw [allowed,pack]
  refine ⟨by simp [a.1],by simpa using a.2.1,?_⟩
  intro p t
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp t
  apply tiny e
  intro i
  unfold read
  split
  · exact a.2.2 x b _
  exact Nat.zero_le _

theorem test {d} {S T : Stair.Basis (2^d)}
    (h : matchesAt (d+1) true (pack d S) (pack d T)) : Stair.Contains S T := by
  intro y e
  rw [matchesAt,pack,pack,answer,ite_eq_left rfl] at h
  obtain ⟨p,t,v⟩ := h _ (List.mem_map_of_mem e)
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp t
  refine ⟨x,b,fun i => ?_⟩
  have l := reflect d false (read x) (read y) v.2 i.val i.isLt
  simpa [read,i.isLt] using l

theorem payload {n} (h : 2 ≤ n) : Stair.run (2^n) n ≤ run n := by
  obtain ⟨x,g,a⟩ := (Stair.exactRun (2^n) n).1
  apply (optimum n).2
  exact ⟨fun i => pack n (x i),fun i l => cost (by omega) (g i l),
    fun i j e w t => a i j e w (test t)⟩

open PlotScale

def haul (n : Nat) := Stair.layer (2^n-4) n

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (haul n) n < run n := by
  let r := 2^n-4
  have t : n < 2^n := Nat.lt_two_pow_self
  have g : n ≤ Stair.layer r n := Nat.le_of_lt (Stair.grows r n h)
  have c : repeatOp unit (haul n) n ≤ Stair.layer 1 (Stair.layer r n) := iterMono h g _
  have d := Stair.higher (r:=1) (k:=r) (Nat.le_trans h g) (by unfold r;omega)
  have e : Stair.layer r (Stair.layer r n) ≤ Stair.layer (r+1) n :=
    Calculus.repeatBound (Stair.mono r) (fun _ u => Nat.le_of_lt (Stair.grows _ _ u))
      h (Nat.le_refl n) (by omega : 2 ≤ n)
  have f := Stair.dominate (r+1) n h
  rw [show 3+(r+1) = 2^n by unfold r;omega] at f
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans c (Nat.le_trans d e)) f)
    (payload (by omega))

end Plans

theorem fiftyFirstLarge : 256 ≤ fiftyFirstEntry :=
  Nat.le_trans fiftiethLarge (Nat.le_of_lt fiftyFirstWins)

namespace PlotScale
theorem fiftySecondJump :
    repeatOp unit (Plans.haul fiftyFirstEntry) fiftyFirstEntry < fiftySecondEntry :=
  Plans.lower (Nat.le_trans (by decide) fiftyFirstLarge)
end PlotScale

theorem fiftySecondWins : fiftyFirstEntry < fiftySecondEntry := by
  have h : 4 ≤ fiftyFirstEntry := Nat.le_trans (by decide) fiftyFirstLarge
  have u : 0 < Plans.haul fiftyFirstEntry := Nat.lt_trans (by omega) (Stair.grows _ _ h)
  exact Nat.lt_trans (PlotScale.steps h u) PlotScale.fiftySecondJump

end
end TreeColors
