import ColorPriority

namespace TreeColors
noncomputable section
namespace Ratio
open Rewrite

theorem applyFirst {x y} {p : Fraction} (l : 0 < p.2) (e : x*p.1=p.2*y)
    (P : Program) : next x (p::P) = some y := by
  rw [next,ite_eq_left (show p.2 ∣ x*p.1 from ⟨y,e⟩),Nat.div_eq_of_eq_mul_right l e]

theorem skipHead {x p} (s : ¬Eligible x p) (Q) : next x (p::Q) = next x Q := by
  unfold Eligible at s;rw [next,ite_eq_right s]

theorem backStep {n k r} (p : Reserve n k r) (a b) :
    Step (engine n) (store n a (b+1) r) (store n (a+1) b r) := by
  rw [Step,idle (cleared p _ _),core]
  apply applyFirst
  · exact pos ..
  simp only [store,back,Nat.pow_succ]
  ac_rfl

theorem unoccupied {n k r} (p : Reserve n k r) (a) :
    ¬ Eligible (store n a 0 r) (back n) := by
  apply miss (d:=B n) (big ..) (Nat.dvd_refl _)
  · simp only [store,Nat.pow_zero,Nat.mul_one]
    apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros;omega))
    apply Nat.Coprime.pow_right
    apply apart <;> (try unfold slots) <;> omega
  apply apart <;> (try unfold slots) <;> omega

theorem release {n r} (p : Reserve n 0 r) (a) :
    Step (engine n) (store n a 0 (ticket n 0*r)) (store n (a+1) 0 r) := by
  have s := p.put (Nat.le_refl _) (Nat.zero_le n)
  rw [Step,idle (cleared s _ _),core,skipHead (unoccupied s _)]
  apply applyFirst
  · exact pos ..
  simp only [store,take,Nat.pow_succ]
  ac_rfl

theorem noTake {n r k} (p : Reserve n k r) (l : 0 < k) (a) :
    ¬Eligible (store n a 0 r) (take n) := by
  apply miss (d:=ticket n 0) (big ..) (Nat.dvd_refl _)
  · simp only [store,Nat.pow_zero,Nat.mul_one]
    apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros;omega))
    apply Nat.Coprime.pow_right
    apply apart <;> (try unfold slots) <;> omega
  apply apart <;> (try unfold slots) <;> omega

theorem noWake {n r k} (p : Reserve n k r) (a) (j : Nat) (l : j < n) (t : j+1 < k) :
    ¬Eligible (store n a 0 r) (wake n j) := by
  apply miss (d:=ticket n (j+1)) (big ..) (Nat.dvd_refl _)
  · simp only [store,Nat.pow_zero,Nat.mul_one]
    apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros;omega))
    apply Nat.Coprime.pow_right
    apply apart <;> (try unfold slots) <;> omega
  apply apart <;> (try unfold slots) <;> omega

theorem handles {n k r} (l : k < n) (p : Reserve n (k+1) r) (a) :
    Step (engine n) (store n a 0 (ticket n (k+1)*r)) (hot n k*store n a 0 r) := by
  have h := p.put (Nat.le_refl _) l
  rw [Step,idle (cleared h _ _),core,skipHead (unoccupied h _),
    skipHead (noTake h (Nat.succ_pos k) _)]
  have w : Skip (store n a 0 (ticket n (k+1)*r)) ((List.range k).map (wake n)) :=
    skipAll (fun j t => noWake h _ j (by omega) (by omega))
  have eq : List.range n = List.range k ++ [k] ++
      (List.range (n-(k+1))).map (fun j => k+1+j) := by
    rw [← List.range_succ,← List.range_add,Nat.add_sub_of_le l]
  rw [group,eq,List.map_append,List.map_append,List.append_assoc,skip w]
  apply applyFirst (p:=wake n k)
  · exact pos ..
  simp only [store,wake]
  ac_rfl

theorem terminal (n a) : next (store n a 0 1) (engine n) = none := by
  have h : Reserve n (n+1) 1 := fun _ _ _ => Nat.coprime_one_right _
  rw [idle (cleared h _ _),core,skipHead (unoccupied h _),skipHead (noTake h (Nat.succ_pos _) _)]
  exact stop (skipAll (fun j t => noWake h a j t (by omega)))

end Ratio

end
end TreeColors
