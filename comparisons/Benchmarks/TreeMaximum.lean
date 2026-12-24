import TreeLanguage

/-! A maximum for exactly the set-theoretic predicate TreeNumber.BadLen.
The domain of each tree is a subset of its allowed von Neumann numerals.
An embedding of finite trees gives a set of ordered pairs in the formula. -/
namespace TreeExistence
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open Descriptive Descriptive.GameComparison TreeNumber
open SetCoding (N E)
namespace Data
variable {d : Data} {i j : ℕ} {x y z : Z}

def vertices (d : Data) (i : ℕ) :=
  ((Finset.range (i+1)).image N).filter (d.Has (N i))

theorem vertex (h : d.Valid (N i)) : x ∈ d.vertices i ↔ d.Has (N i) x := by
  rw [vertices,Finset.mem_filter]
  refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
  rcases (h.2 x hx).1 with p|p
  · obtain ⟨k,lt,e⟩ := (smaller _ _).mp p
    subst x
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_lt lt),rfl⟩
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),p.symm⟩

def make (h : d.Valid (N i)) : T where
  v := d.vertices i
  rt := choose h.1
  col := fun x => (decide (E d.red (N i) x),decide (E d.blue (N i) x))
  rel := d.L (N i)
  member := (vertex h).mpr (choose_spec h.1).1
  least := fun x hx => (choose_spec h.1).2 x ((vertex h).mp hx)
  refl := fun x hx => (h.2 x ((vertex h).mp hx)).2.2.1
  anti := fun x hx y hy a b =>
    ((h.2 x ((vertex h).mp hx)).2.2.2 y ((vertex h).mp hy)).1 ⟨a,b⟩
  trans := fun x hx y hy z hz a b =>
    (((h.2 x ((vertex h).mp hx)).2.2.2 y ((vertex h).mp hy)).2 z ((vertex h).mp hz)).1 ⟨a,b⟩
  chain := fun x hx y hy z hz a b =>
    (((h.2 x ((vertex h).mp hx)).2.2.2 y ((vertex h).mp hy)).2 z ((vertex h).mp hz)).2 ⟨a,b⟩

theorem limited (h : d.Valid (N i)) : (make h).Limited i := by
  intro x hx
  obtain ⟨k,e,p⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  exact ⟨⟨k,Finset.mem_range.mp e⟩,p.symm⟩
theorem meetEq (h : d.Valid (N i)) :
    (make h).meet x y z ↔ d.Meet (N i) x y z := by
  exact and_congr Iff.rfl ⟨fun e w hw a => e _ ((vertex h).mpr hw) a.1 a.2,
    fun e w hw a b => e _ ((vertex h).mp hw) ⟨a,b⟩⟩

def pairsOf (f : Z → Z) := ZFSet.range fun k : ℕ => ZFSet.pair (N k) (f (N k))
theorem pairs (f : Z → Z) (h : d.Valid (N i)) (hx : d.Has (N i) x) :
    E (pairsOf f) x y ↔ f x = y := by
  constructor
  · intro a
    obtain ⟨k,e⟩ := ZFSet.mem_range.mp a
    obtain ⟨u,v⟩ := ZFSet.pair_inj.mp e
    exact u ▸ v
  · rintro rfl
    obtain ⟨k,rfl⟩ := limited h x ((vertex h).mpr hx)
    exact ZFSet.mem_range.mpr ⟨k.val,rfl⟩

theorem convert (a : d.Valid (N i)) (b : d.Valid (N j)) (e : Emb (make a) (make b)) :
    d.Related (N i) (N j) := by
  obtain ⟨f,inclusion,col,inj,preserve⟩ := e
  refine ⟨pairsOf f,fun x h => ⟨_,(vertex b).mp (inclusion x ((vertex a).mpr h)),
    (pairs f a h).mpr rfl⟩,?_⟩
  intro x hx u _ hxu
  have xe := (pairs f a hx).mp hxu
  subst u
  have vx := (vertex a).mpr hx
  have cc := col x vx
  simp only [make,Prod.mk.injEq,decide_eq_decide] at cc
  refine ⟨cc.1.symm,cc.2.symm,?_⟩
  intro y hy v _ hyv
  have ye := (pairs f a hy).mp hyv
  subst v
  have vy := (vertex a).mpr hy
  refine ⟨⟨congrArg f,inj x vx y vy⟩,?_⟩
  intro z hz w _ hzw hm
  have ze := (pairs f a hz).mp hzw
  subst w
  exact (meetEq b).mp (preserve x vx y vy z ((vertex a).mpr hz) ((meetEq a).mpr hm))
end Data

theorem bounded : ∃ k : ℕ, ∀ n, BadLen n → n ≤ k := by
  obtain ⟨k,hk⟩ := T.bound
  refine ⟨k,?_⟩
  intro n hn
  obtain ⟨d,h⟩ := (corresponds n).mp hn
  by_cases h0 : 0 < n
  · let f (i : ℕ) := if e : i < n then Data.make (h i e).1 else Data.make (h 0 h0).1
    apply hk n f
    constructor
    · intro i hi
      dsimp [f]
      rw [dite_eq_left hi]
      exact Data.limited _
    · intro i hi j hj lt emb
      dsimp [f] at emb
      rw [dite_eq_left hi,dite_eq_left hj] at emb
      exact (h i hi).2 j hj lt (Data.convert _ _ emb)
  omega

theorem empty : BadLen 0 :=
  (corresponds 0).mpr ⟨⟨∅,∅,∅,∅⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem maximum : Cited.TreeMaximum := by
  obtain ⟨k,h⟩ := bounded
  exact ⟨Nat.findGreatest BadLen k,Nat.findGreatest_spec (Nat.zero_le k) empty,
    fun _ a => Nat.le_findGreatest (h _ a) a⟩

abbrev treeValue := Cited.TREE3 maximum
theorem actual : IsTREE3 treeValue := Cited.TREE3_spec maximum
#print axioms maximum
#print axioms actual

end
end TreeExistence
