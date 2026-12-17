import CaucusCount

/-! The minimum closed neighbourhood argument of Wood, in cubed form.
Committees need only be distinguished on the roster that is left. -/
namespace Caucus
open Classical
noncomputable section

theorem noNames {l : List Committee} (h : l.Pairwise (distinct [])) : l.length ≤ 1 := by
  match l with
  | [] => decide
  | [_] => exact Nat.le_refl _
  | a::b::l => exact ((List.pairwise_cons.mp h).1 b (by simp) (by simp)).elim

theorem upper (v : Roster) {r : Conflict} {l : List Committee} (g : graph r)
    (h : family r v l) : l.length^3 ≤ 3^v.length := by
  by_cases empty : v = []
  · subst v
    exact Nat.le_trans (Nat.pow_le_pow_left (noNames h.2) 3) (by decide)
  obtain ⟨x,p,small⟩ := extremum v (fun i => (circle r v i).length) empty
  have e : x ∈ circle r v x := inside.mpr ⟨p,g.1 _⟩
  have nz : circle r v x ≠ [] := by intro a; rw [a] at e; simp at e
  obtain ⟨y,q,big⟩ := frequent _ l nz
  have member := (inside.mp q).1
  have s := small y member
  have a := split r v y
  have b : 0 < (circle r v x).length := List.length_pos_iff.mpr nz
  have d : (rest r v y).length < v.length := by omega
  have c := upper (rest r v y) g (h.reduce g member)
  have t : ∀ z ∈ l, ∃ i ∈ circle r v x, z i := by
    intro z u
    obtain ⟨i,j,k,w⟩ := (h.1 z u).2 x p
    exact ⟨i,inside.mpr ⟨j,k⟩,w⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (cover _ _ _ t big) 3)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul (cube _) c)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
termination_by v.length

end
end Caucus
