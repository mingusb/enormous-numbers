import ColorOpen

namespace TreeColors
noncomputable section
namespace Beacons
open Ramsey Machine Scan OpenSet

def total (x : Rate) : Rate
  | 0 => x 1
  | j+1 => total x j + x (j+2)
def fires (n : Nat) (b : Box) (x : Rate) :=
  ∃ m, Eval b.p b.e n 0 0 m ∧ ∃ j, Eval b.q b.d m (total x j) (x 0) 0
def steady (n : Nat) (x : Rate) :=
  Increases x ∧ ∀ b, Size n b → same (fires n b) x
def start (n) := minimum (fun k => ∃ x, steady n x ∧ x n = k)

end Beacons

def sixtiethEntry := Beacons.start fiftyNinthEntry

namespace Beacons
open Ramsey Machine Scan OpenSet

theorem determined {x y : Rate} {j} (p : Agree (j+2) x y) : total x j = total y j := by
  induction j with
  | zero => exact p 1 (by decide)
  | succ j ih =>
    rw [total,total,p (j+2) (by omega),ih (fun i h => p i (by omega))]

theorem visible (n b) : openEvent (fires n b) := by
  rintro x ⟨m,a,j,e⟩
  refine ⟨j+2,fun y l => ⟨m,a,j,?_⟩⟩
  rw [← determined l,← l 0 (by omega)]
  exact e

theorem first (n) : (∃ x, steady n x ∧ x n = start n) ∧ ∀ y, steady n y → start n ≤ y n := by
  let l := pool n
  let boxes := l.flatMap (fun p => l.flatMap (fun e =>
    l.flatMap (fun q => l.map (Box.mk p e q))))
  have tests (b) (s : Size n b) : fires n b ∈ boxes.map (fires n) := by
    obtain ⟨u,v⟩ := s
    refine List.mem_map.mpr ⟨b,?_,rfl⟩
    exact List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
        ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩
  obtain ⟨x,p,t⟩ := galvin (boxes.map (fires n)) (by
    intro P q
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp q
    exact visible n b)
  have u : steady n x := ⟨p,fun b s => t _ (tests b s)⟩
  obtain ⟨g,v⟩ := minimumSpec (P:=fun k => ∃ y, steady n y ∧ y n = k) ⟨_,x,u,rfl⟩
  exact ⟨g,fun _ e => v _ ⟨_,e,rfl⟩⟩

theorem skips {i j : Nat} (p : i ≤ j) :
    Increases (fun k => if k=0 then i else j+k) := by
  apply increasesOfStep
  intro t
  split <;> simp <;> omega

theorem tailPrice (x : Rate) (j) : x 1 ≤ total x j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem forced {x : Rate} (h : Increases x) (g : Rate)
    (u : same (fun y => y 1 ≤ g (y 0)) x) (i) : g (x i) < x (i+1) := by
  let j := i+g (x i)
  have a := u (fun k => i+k) (fun k => if k=0 then i else j+k)
    (fun _ _ p => Nat.add_lt_add_left p _) (skips (by unfold j;omega))
  simp at a
  have b := Front.order h (j+1)
  apply Nat.lt_of_not_ge
  intro e
  have := a.mp e
  unfold j at *
  omega

end Beacons

end
end TreeColors
