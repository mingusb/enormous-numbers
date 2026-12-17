import BinderySeed

namespace Bindery
open Classical
noncomputable section

open Locks

theorem simulate {n} {r : Rel} (h : made r n) : visible r (2*n) := by
  unfold made at h
  induction n generalizing r with
  | zero => exact primaries _ h
  | succ n ih =>
    rw [build] at h
    rw [Nat.mul_succ]
    simp only [List.mem_append] at h
    rcases h with ((a|a)|a)|a
    · exact (ih a).raise (by omega)
    · obtain ⟨p,k,rfl⟩ := List.mem_map.mp a
      exact (ih k).converse.raise (by omega)
    · obtain ⟨p,k,rfl⟩ := List.mem_map.mp a
      exact (ih k).complement.raise (by omega)
    obtain ⟨p,k,m⟩ := List.mem_flatMap.mp a
    obtain ⟨q,g,e⟩ := List.mem_flatMap.mp m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · exact ((ih k).intersection (ih g)).raise (by omega)
    exact (ih k).path (ih g)

theorem room : 2*(budget+8) ≤ depth := by
  rw [depth,seedSize,budget,budgetSize]
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 8*128 ≤ 7228))
  rw [Nat.pow_mul 2 8 128]
  decide

theorem printed {r : Rel} {n : Nat} (h : made r n) (u : n ≤ budget+8) :
    (fun i => r (natural i) (natural i)) ∈ catalogues := by
  obtain ⟨p,s,v⟩ := (simulate h .a .b).raise
    (Nat.le_trans (Nat.mul_le_mul_left 2 u) room)
  refine List.mem_map.mpr ⟨_,s,?_⟩
  funext i
  apply propext
  have e := v (fun _ => plant (natural i))
  simp only [back] at e
  exact e

end
end Bindery
