import CanopyPanels
import CanopyStages

namespace Canopy
open Classical
noncomputable section

universe u
variable {X : Type u} {l : Panel X} {s : Nat → X} {r : Nat → Prop}
  {i j n m : Nat} {w : List (Nat → Prop)}

theorem tape (h : ∀ i j, readout l (s i) (s i) = readout l (s j) (s j) → (r i ↔ r j)) :
    r ∈ tapes l s := by
  let yes := fun a => decide (∃ i, readout l (s i) (s i) = a ∧ r i)
  refine List.mem_map.mpr ⟨(cards l).filter yes,kept _ _,?_⟩
  funext i
  apply propext
  simp only [List.mem_filter,covered,true_and,yes,decide_eq_true_eq]
  exact ⟨fun ⟨j,e,p⟩ => (h j i e).mp p,fun p => ⟨i,rfl,p⟩⟩

theorem lit : Growing spark where
  tall n := Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  order h := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)

theorem primed (w) : Growing (prime w) where
  tall n := Nat.lt_of_le_of_lt (Nat.le_add_left n w.length) ((runs lit (ignition w)).tall _)
  order h := (runs lit _).order (Nat.add_le_add_left h _)

theorem safe (h : ¬ r m) (e : i+n = m) : Acc (track r) i := by
  induction n generalizing i with
  | zero =>
    have : i = m := e
    subst i
    exact Acc.intro m fun _ a => False.elim (h a.2)
  | succ n ih =>
    refine Acc.intro i ?_
    intro j a
    rw [a.1]
    exact ih (by omega)

theorem fires (a : Acc (track r) i) (p : ∀ j, i ≤ j → j < i+m → r j) (n) :
    tower m (spark n) ≤ run spark (descend (track r) i) n := by
  induction m generalizing i with
  | zero => exact atLeast lit _ _
  | succ m ih =>
    have e : track r (chosen i 0) i := ⟨rfl,p i (Nat.le_refl _) (by omega)⟩
    have u := ih (i:=i+1) (a.inv e) (fun j x y => p j (by omega) (by omega))
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) u)
      (followsEdge lit a e (Nat.zero_le n)))

theorem charge (v : r ∈ w) (h : ∃ i, ¬ r i) (p : ∀ i, i < m → r i) (n) :
    tower (m+1) (spark (w.length+n)) < prime w n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp v
  obtain ⟨j,u⟩ := h
  have a := safe u (Nat.zero_add _)
  have t := fires (m:=m) a (fun i _ r => p i (by omega)) (w.length+n)
  have l : i ≤ w.length+n := by omega
  have b := across lit (fun k => descend (track (w[k]?.getD (fun _ => False))) 0) l
  rw [List.getElem?_eq_getElem hi] at b
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) t) b

theorem initialCharge (v : r ∈ w) (h : ∃ i, ¬ r i) (p : ∀ i, i ≤ m → r i) :
    m < prime w 0 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _)
    (tower_high _ _)) (charge (m:=m) v h (fun i t => p i (Nat.le_of_lt t)) 0)

end
end Canopy
