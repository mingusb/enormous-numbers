import ParityTrace

namespace Parity
open Classical
noncomputable section

open Caucus (population rounds)

attribute [local irreducible] depth rounds population

theorem beyond (l : List Nat) (a : l.Nodup) (h : 0 < l.length) :
    ∃ j ∈ l, l.length ≤ j+1 := by
  apply Classical.byContradiction
  intro no
  have e : l ⊆ List.range (l.length - 1) := by
    intro i c
    apply List.mem_range.mpr
    exact Nat.lt_of_not_ge (fun u => no ⟨_,c,by omega⟩)
  have x := a.length_le_of_subset e
  rw [List.length_range] at x
  omega

theorem ceil (f : Nat → Nat) (l : List Nat) : ∃ n, ∀ i ∈ l, f i < n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨f a+1+n,?_⟩
    intro i p
    rcases List.mem_cons.mp p with rfl | u
    · omega
    have := h i u
    omega

theorem widthBound {f : Nat → Nat} (g : Spectrum.binary (fun i j => i ≤ f j))
    {p l} (v : Caucus.ballot rounds p) (e : Caucus.electorate p l) {j} (k : j ∈ l) :
    f j < width bank := by
  obtain ⟨n,a⟩ := ceil f l
  let x := testRow (fun i j => i ≤ f j) p
  have u : short n x := by
    intro i h
    cases z : x i with
    | false => rfl
    | true =>
      obtain ⟨r,b,w⟩ := run.mp z
      exact False.elim (Nat.not_le_of_gt (a r ((e.2 r).mpr b)) (Nat.le_trans h w))
  have t : x (f j) = true := run.mpr ⟨j,(e.2 j).mp k,Nat.le_refl _⟩
  apply Nat.lt_of_not_ge
  intro h
  have w := (attained cutoff).1 x (inBank g v) ⟨_,u⟩ _ h
  simp [t] at w

theorem prices {H : Nat → Nat} (g : Spectrum.binary (fun i j => i ≤ H (3^(j+1))))
    (h : 0 < population) : ∃ n, 3^population ≤ n ∧ H n < width bank := by
  obtain ⟨p,l,v,e,w⟩ := Caucus.achieved.1
  obtain ⟨j,k,t⟩ := beyond l e.1 (w.symm ▸ h)
  rw [w] at t
  exact ⟨_,Nat.pow_le_pow_right (by decide) t,widthBound g v e k⟩

end
end Parity
