import LocksOrigin
import LocksGames
import SpectrumVictory

namespace Locks
open Classical
noncomputable section

open Distances (pattern rare)
variable {I : Type 5} {e : I → Object} {n : Nat} {x : I → Nat}

theorem rarity (r : computes e (fun i => natural (x i)) n) :
    answers e (fun i => rare pattern (x i)) (n+observation+24) := by
  have a := (r.shift natural).shift natural
  have b := (current (attach e natural) natural).raise (show 0 ≤ n+2 by omega)
  have k := (current e natural).shift natural
  have p := (appearance a b).imp (le b k)
  have u := natDomain.every (P:=fun i : I × Nat => fun j =>
    pattern (x i.1) j → j ≤ i.2) p
  have t := natDomain.some (P:=fun i k => ∀ j, pattern (x i) j → j ≤ k) u
  apply (t.raise (by omega)).change
  intro i
  exact ⟨fun ⟨k,h⟩ => ⟨k+1,fun j z => Nat.lt_succ_of_le (h j z)⟩,
    fun ⟨k,h⟩ => ⟨k,fun j z => Nat.le_of_lt (h j z)⟩⟩

theorem wide : ∃ d, rare pattern d ∧ Distances.palette ≤ d+1 := by
  have hi : 256 ≤ Distances.palette := TreeColors.ninetySixthLarge
  by_cases a : ∃ d, rare pattern d ∧ Distances.palette ≤ d+1
  · exact a
  have u : ∀ d, rare pattern d → d < Distances.palette-1 := by
    intro d h
    have v := Nat.lt_of_not_ge (fun z => a ⟨d,h,z⟩)
    omega
  have t := Distances.optimum.2 _ _ (Distances.wheel (by omega) u)
  omega

end
end Locks
