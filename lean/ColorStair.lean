import ColorIndex

/-! Containment in the opposite direction for arbitrary monomial ideals.
An exponent vector belongs when it lies above one of the generators. -/
namespace TreeColors
open Classical
noncomputable section
namespace Stair
open Vectors

abbrev Basis (d : Nat) := List (Vec d)

def Contains {d} (u v : Basis d) :=
  ∀ y ∈ v, ∃ x ∈ u, Fits x y

def Small {d} (t : Nat) (u : Basis d) :=
  u ≠ [] ∧ u.length ≤ t ∧ ∀ x ∈ u, Box t x

def run (d n : Nat) := record (@Contains d) (fun i => Small (n+i))

end Stair

def twentySecondEntry := Stair.run twentyFirstEntry twentyFirstEntry

namespace Stair
open Vectors

/-- A zero upper endpoint denotes an unbounded axis. Positive endpoints
are excluded. A finite union of these boxes describes the complement. -/
def below (a b : Nat) := b = 0 ∨ (0 < a ∧ a ≤ b)
def nested {d} (a b : Vec d) := ∀ i, below (a i) (b i)
def inside {d} (x a : Vec d) := ∀ i, a i = 0 ∨ x i < a i

theorem axes : Inevitable below := by
  intro x
  by_cases h : ∃ j, 0 < j ∧ x j = 0
  · obtain ⟨j,l,e⟩ := h
    exact ⟨0,j,l,.inl e⟩
  obtain ⟨i,j,l,e⟩ := naturalOrder (fun i => x (i+1))
  exact ⟨i+1,j+1,Nat.succ_lt_succ l,.inr
    ⟨Nat.pos_of_ne_zero (fun z => h ⟨_,Nat.succ_pos i,z⟩),e⟩⟩

theorem corners (d) : Inevitable (@nested d) := by
  induction d with
  | zero => exact fun _ => ⟨0,1,by decide,fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro x
    obtain ⟨f,h,g⟩ := goodPart axes (fun i => x i 0)
    obtain ⟨i,j,l,e⟩ := ih (fun k a => x (f k) a.succ)
    refine ⟨f i,f j,h l,?_⟩
    intro a
    induction a using Fin.cases with
    | zero => exact g l
    | succ a => exact e a

def restrict (x y : Nat) := if x = 0 then y else min x y

theorem clip {x y z} (h : 0 < y) :
    (restrict x y = 0 ∨ z < restrict x y) ↔ (x = 0 ∨ z < x) ∧ z < y := by
  unfold restrict
  split <;> omega

def cut {d} (a v : Vec d) (i : Fin d) : Vec d :=
  fun j => if j = i then restrict (a i) (v i) else a j

def pieces {d} (a v : Vec d) :=
  ((List.finRange d).filter fun i => 0 < v i).map (cut a v)

theorem splitBox {d} (x a v : Vec d) :
    (∃ b ∈ pieces a v, inside x b) ↔ inside x a ∧ ¬Fits v x := by
  constructor
  · rintro ⟨_,p,r⟩
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp p
    have pos : 0 < v i := of_decide_eq_true (List.mem_filter.mp m).2
    have t := r i
    simp only [cut,ite_true,clip pos] at t
    refine ⟨fun j => ?_,fun h => Nat.not_le_of_lt t.2 (h i)⟩
    by_cases l : j = i
    · subst j; exact t.1
    simpa only [cut,ite_eq_right l] using r j
  rintro ⟨u,p⟩
  obtain ⟨i,e⟩ := Classical.not_forall.mp p
  have pos : 0 < v i := by omega
  refine ⟨_,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,
    decide_eq_true pos⟩,rfl⟩,?_⟩
  intro j
  by_cases l : j = i
  · subst j
    simpa only [cut,ite_true,clip pos] using And.intro (u i) (Nat.lt_of_not_ge e)
  simpa only [cut,ite_eq_right l] using u j

def holes {d} : Basis d → List (Vec d)
  | [] => [fun _ => 0]
  | v :: u => (holes u).flatMap (fun a => pieces a v)

theorem outside {d} (u : Basis d) (x : Vec d) :
    (∃ b ∈ holes u, inside x b) ↔ ∀ v ∈ u, ¬ Fits v x := by
  induction u with
  | nil => exact ⟨fun _ _ p => (by cases p),fun _ => ⟨_,List.mem_cons_self,fun _ => .inl rfl⟩⟩
  | cons v u ih =>
    rw [holes]
    constructor
    · rintro ⟨b,p,r⟩
      obtain ⟨a,m,c⟩ := List.mem_flatMap.mp p
      obtain ⟨g,e⟩ := (splitBox x a v).mp ⟨b,c,r⟩
      exact List.forall_mem_cons.mpr ⟨e,ih.mp ⟨a,m,g⟩⟩
    intro p
    obtain ⟨e,t⟩ := List.forall_mem_cons.mp p
    obtain ⟨a,m,c⟩ := ih.mpr t
    obtain ⟨b,s,g⟩ := (splitBox x a v).mpr ⟨c,e⟩
    exact ⟨b,List.mem_flatMap.mpr ⟨_,m,s⟩,g⟩

theorem expand {d} {u v : List (Vec d)} (e : Embeds nested u v) :
    ∀ a ∈ u, ∃ b ∈ v, nested a b := by
  induction e with
  | nil => intro _ r; cases r
  | drop _ ih =>
    intro a p
    obtain ⟨b,m,r⟩ := ih _ p
    exact ⟨_,List.mem_cons_of_mem _ m,r⟩
  | keep h _ ih =>
    intro a p
    rcases List.mem_cons.mp p with rfl|p
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨b,m,r⟩ := ih _ p
    exact ⟨_,List.mem_cons_of_mem _ m,r⟩

theorem cover {d} {u v : Basis d} (e : Embeds nested (holes u) (holes v)) :
    Contains u v := by
  intro y m
  apply Classical.byContradiction
  intro p
  obtain ⟨a,t,g⟩ := (outside u y).mpr (fun x h r => p ⟨x,h,r⟩)
  obtain ⟨b,r,l⟩ := expand e _ t
  have k : inside y b := by
    intro i
    have hi := l i
    have gi := g i
    unfold below at hi
    omega
  exact (outside v y).mp ⟨b,r,k⟩ y m (fun _ => Nat.le_refl _)

theorem maclagan (d) : Inevitable (@Contains d) := by
  intro x
  obtain ⟨i,j,h,e⟩ := Embeds.higman (corners d) (fun i => holes (x i))
  exact ⟨i,j,h,cover e⟩

theorem exactRun (d n) :
    Peak (fun k => ∃ x, Avoid (@Contains d) (fun i => Small (n+i)) k x) (run d n) := by
  apply recordExact (maclagan d)
  intro i
  obtain ⟨xs,h⟩ := boxes d (n+i)
  exact ⟨words xs (n+i),fun _ s => wordsMem s.2.1 (fun a p => h _ (s.2.2 a p))⟩

end Stair

end
end TreeColors
