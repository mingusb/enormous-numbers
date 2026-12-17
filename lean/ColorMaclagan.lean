import ColorStair

namespace TreeColors
noncomputable section
namespace Stair
open Vectors

def tags {d} (x : Vec d) : Basis 3 :=
  (List.finRange d).map (fun i => consV i.val (consV (d-i.val) (consV (x i) default)))

theorem tagSmall {d t} (p : 0 < d) (l : d ≤ t) {x : Vec d} (b : Box t x) :
    Small t (tags x) := by
  have e : (tags x).length = d := by simp [tags]
  refine ⟨fun u => by rw [u] at e; simp at e; omega, e.symm ▸ l,?_⟩
  intro y q
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp q
  intro a
  induction a using Fin.cases with
  | zero => exact (show i.val ≤ t by omega)
  | succ a =>
    induction a using Fin.cases with
    | zero => exact (show d-i.val ≤ t by omega)
    | succ a =>
      induction a using Fin.cases with
      | zero => exact b i
      | succ a => exact Fin.elim0 a

theorem tagFit {d} {x y : Vec d} (b : Contains (tags x) (tags y)) : Fits x y := by
  intro i
  obtain ⟨u,m,r⟩ := b _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  have a : j.val ≤ i.val := r 0
  have c : d-j.val ≤ d-i.val := r (Fin.succ 0)
  have eq : j = i := Fin.ext (by omega)
  subst j
  exact r (Fin.succ (Fin.succ 0))

theorem three {n : Nat} (h : 4 ≤ n) : PlotScale.unit n < run 3 n := by
  apply Nat.lt_of_lt_of_le (Vectors.above n h)
  obtain ⟨x,b,r⟩ := (Vectors.exactRun n n).1
  apply (exactRun 3 n).2
  exact ⟨fun i => tags (x i),fun i t => tagSmall (by omega) (by omega) (b i t),
    fun i j l t e => r i j l t (tagFit e)⟩

def mark {d} (i : Nat) (u : Basis d) : Basis (d+1) :=
  u.map (consV i)

def meet {d} (x y : Basis d) := y ≠ [] ∧ Contains x y

theorem marker (d) :
    Coding (@meet d) (@Small d) (@meet (d+1)) (@Small (d+1)) mark 0 := by
  constructor
  · intro t j x _ _ l b
    refine ⟨by simpa [mark] using b.1,by simpa [mark] using b.2.1,?_⟩
    intro y e
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp e
    intro a
    induction a using Fin.cases with
    | zero => exact l
    | succ i => exact b.2.2 v m i
  intro i j x y _ _ r
  have ye : y ≠ [] := fun h => r.1 (by rw [h]; rfl)
  have map (v) (m : v ∈ y) : i ≤ j ∧ ∃ u ∈ x, Fits u v := by
    obtain ⟨w,e,h⟩ := r.2 _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    obtain ⟨u,q,rfl⟩ := List.mem_map.mp e
    exact ⟨h 0,u,q,fun a => h a.succ⟩
  obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ ye
  exact ⟨(map z m).1,ye,fun v m => (map _ m).2⟩

theorem amplify (d n : Nat) :
    bank (run d) n n - n ≤ run (d+1) n := by
  have plays (m) : ∃ x, Avoid (@meet d) (fun i => Small (m+i)) (run d m) x := by
    obtain ⟨x,b,q⟩ := (exactRun d m).1
    exact ⟨x,b,fun i j l t p => q i j l t p.2⟩
  obtain ⟨x,⟨b,q⟩,_⟩ := pack (marker d) plays n n (Nat.zero_le _) (Nat.le_refl _)
  exact (exactRun _ _).2 _ ⟨x,b,fun i j l t p => q i j l t ⟨(b j t).1,p⟩⟩

end Stair

end
end TreeColors
