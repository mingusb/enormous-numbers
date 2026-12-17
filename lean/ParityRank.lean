import ParityBasis

namespace Parity
open Classical
noncomputable section

abbrev allRows (n) := (chain n).map Prod.fst

theorem noRepeat (n) : (allRows n).Nodup := by
  unfold allRows List.Nodup
  rw [List.pairwise_map]
  apply (order n).imp_of_mem
  intro x y _ v b e
  apply b
  change x.1 = y.1 at e
  rw [e]
  exact (validPair v).2.2

theorem present {n x} (h : short n x) : x ∈ allRows n := by
  induction n generalizing x with
  | zero =>
    have e : x = zero := funext fun i => h _ (Nat.zero_le i)
    simp [allRows,e,chain]
  | succ n ih =>
    have z : short n (shift x) := fun i v => h _ (Nat.succ_le_succ v)
    obtain ⟨p,d,e⟩ := List.mem_map.mp (ih z)
    have t : extend (x 0) p ∈ chain (n+1) := by
      rw [chain]
      cases x 0
      · exact List.mem_append_right _ (List.mem_map_of_mem d)
      · exact List.mem_append_left _ (List.mem_map_of_mem d)
    exact List.mem_map.mpr ⟨_,t,by simp only [extend,e];funext i;cases i <;> rfl⟩

def line (z : Row) : Tile := (fun x => decide (x = z),fun y => decide (apart z y))

theorem display (l : List Row) (h : l.Nodup) (x y) :
    paint x y (l.map line) = decide (x ∈ l ∧ apart x y) := by
  induction l with
  | nil => simp [paint]
  | cons z l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    by_cases e : x = z
    · subst x
      simp [paint,line,ih b,a]
    simp [paint,line,ih b,e]

theorem fullBoard (n : Nat) : correct (short n) ((allRows n).map line) := by
  intro x h y _
  rw [display _ (noRepeat n)]
  simp [present h]

theorem dimension (n : Nat) : rank (short n) = 2^n := by
  let l := (allRows n).map line
  have v : l.length = 2^n := by simp [l,chainCount]
  have w : ∃ t, correct (short n) t ∧ ∀ u, correct (short n) u → t.length ≤ u.length :=
    ⟨l,fullBoard n,fun u h => Nat.le_trans (Nat.le_of_eq v) (lower h)⟩
  rw [rank,dite_eq_left w]
  exact Nat.le_antisymm (Nat.le_trans ((choose_spec w).2 l (fullBoard n)) (Nat.le_of_eq v))
    (lower (choose_spec w).1)

end
end Parity
