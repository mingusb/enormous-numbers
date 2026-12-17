import ColorGrowth

/-! Positive fractions, tried in order. A step takes the first
fraction for which multiplication gives another whole number. -/
namespace TreeColors
noncomputable section
namespace Ratio
open Rewrite

abbrev Fraction := Nat × Nat
abbrev Program := List Fraction

def Eligible (x : Nat) (p : Fraction) := p.2 ∣ x*p.1

def next (x : Nat) : Program → Option Nat
  | [] => none
  | p::ps => if p.2 ∣ x*p.1 then some (x*p.1 / p.2) else next x ps

def Step (P : Program) (x y : Nat) := next x P = some y
def Halt (P : Program) (x k : Nat) :=
  ∃ y, Path (Step P) k x y ∧ next y P = none

def slots (n : Nat) := 4*n+6
def cap (n : Nat) := (slots n)^((slots n)^2)
def Small (n x : Nat) := 0 < x ∧ x ≤ cap n
def Budget (n x : Nat) (P : Program) :=
  Small n x ∧ P.length ≤ slots n ∧ ∀ q ∈ P, Small n q.1 ∧ Small n q.2
def Length (n k : Nat) := ∃ x P, Budget n x P ∧ Halt P x k
def run (n : Nat) := peak (Length n)

end Ratio

def twentyNinthEntry := Ratio.run twentyEighthEntry

namespace Ratio
open Rewrite

theorem unique {P x i j} (p : Halt P x i) (q : Halt P x j) : i = j := by
  obtain ⟨y,a,h⟩ := p
  induction a generalizing j with
  | stay =>
    obtain ⟨_,e,_⟩ := q
    cases e with
    | stay => rfl
    | via b =>
      unfold Step at b
      rw [h] at b
      cases b
  | via t _ ih =>
    obtain ⟨w,e,s⟩ := q
    cases e with
    | stay =>
      unfold Step at t
      rw [s] at t
      cases t
    | via b z =>
      have u := Option.some.inj (t.symm.trans b)
      subst_vars
      exact congrArg Nat.succ (ih ⟨w,z,s⟩ h)

theorem attained (n : Nat) : Peak (Length n) (run n) := by
  let l := List.range (cap n+1)
  let ps := words (Duet.pairs l) (slots n)
  let L := l.flatMap (fun x => ps.map (Prod.mk x))
  obtain ⟨v,e⟩ := Machine.boundOn L (fun p i => Halt p.2 p.1 i) (fun _ _ _ => unique)
  have good {x} (h : Small n x) : x ∈ l := List.mem_range.mpr (Nat.lt_succ_of_le h.2)
  apply hasPeak (b:=v)
  · rintro k ⟨x,P,⟨a,b,c⟩,s⟩
    have t : P ∈ ps := wordsMem b (fun p h => Duet.pair (good (c p h).1) (good (c p h).2))
    exact e _ (List.mem_flatMap.mpr ⟨_,good a,List.mem_map.mpr ⟨_,t,rfl⟩⟩) _ s
  have u : 0 < cap n := Nat.pow_pos (by unfold slots;omega : 0 < slots n)
  exact ⟨0,1,[],⟨⟨Nat.zero_lt_one,u⟩,Nat.zero_le _,fun _ m => by cases m⟩,1,.stay,rfl⟩

def Skip (x : Nat) (P : Program) := ∀ q ∈ P, ¬ Eligible x q

theorem skip {x P} (h : Skip x P) (Q) : next x (P++Q) = next x Q := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    unfold Eligible at a
    rw [List.cons_append,next,ite_eq_right a]
    exact ih b

theorem stop {x P} (h : Skip x P) : next x P = none := by
  simpa [next] using skip h []

theorem miss {x d} {p : Fraction} (g : 1 < d) (e : d ∣ p.2) (a : Nat.Coprime d x)
    (b : Nat.Coprime d p.1) : ¬ Eligible x p :=
  fun h => Nat.ne_of_gt g ((a.mul_right b).eq_one_of_dvd (Nat.dvd_trans e h))

theorem fires {x y} {p : Fraction} {P : Program}
    (m : p ∈ P) (pos : 0 < p.2) (e : x*p.1 = p.2*y)
    (h : ∀ q ∈ P, Eligible x q → q = p) (Q) : Step (P++Q) x y := by
  induction P with
  | nil => cases m
  | cons q P ih =>
    rw [Step,List.cons_append,next]
    split
    · rename_i g
      have t := h q List.mem_cons_self g
      subst q
      exact congrArg _ (Nat.div_eq_of_eq_mul_right pos e)
    rename_i g
    have w : p ≠ q := by
      rintro rfl
      exact g ⟨y,e⟩
    exact ih ((List.mem_cons.mp m).resolve_left w) (fun _ z => h _ (List.mem_cons_of_mem _ z))

theorem firesAt {x y : Nat} {n i : Nat} {p : Nat → Fraction}
    (l : i < n) (e : x*(p i).1 = (p i).2*y)
    (pos : 0 < (p i).2) (h : ∀ j, j < n → j ≠ i → ¬ Eligible x (p j))
    (Q) : Step ((List.range n).map p ++ Q) x y := by
  apply fires (p:=p i) (List.mem_map.mpr ⟨_,List.mem_range.mpr l,rfl⟩) pos e
  intro q t u
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp t
  have r : j = i := Classical.byContradiction (fun ne => h j (List.mem_range.mp m) ne u)
  rw [r]

theorem skipAll {n x : Nat} {p : Nat → Fraction}
    (h : ∀ j, j < n → ¬ Eligible x (p j)) : Skip x ((List.range n).map p) := by
  intro q t
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp t
  exact h j (List.mem_range.mp m)

end Ratio

end
end TreeColors
