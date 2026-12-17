import ColorVariableWidth

namespace TreeColors
open Classical
noncomputable section
namespace Relabel
open Vectors Ideals Abelian

def exponent (s : Shape) : Vec s.length := fun i => s[i.val]
def mono (s : Shape) : Sheet := ⟨s.length, lone (exponent s)⟩

theorem rebuild (s) : List.ofFn (exponent s) = s := List.ofFn_getElem

theorem inherited {s : Nat → Shape} {m d} {p : Poly d} (h : Made (Old (mono ∘ s) m) p)
    {x} (u : p x = true) : ∃ i < m, ∀ r, rank r (s i) ≤ rank r (List.ofFn x) := by
  induction h with
  | nil => contradiction
  | @gen d p g =>
    obtain ⟨i,v,e⟩ := g
    have w (t : Sheet) (l : t = mono (s i)) (x : Vec t.1) (y : t.2 x = true) :
        ∀ r, rank r (s i) ≤ rank r (List.ofFn x) := by
      subst t
      have b : x = exponent (s i) := of_decide_eq_true y
      change ∀ r, rank r (s i) ≤ rank r (@List.ofFn Nat (s i).length x)
      rw [b,rebuild]
      exact fun _ => Nat.le_refl _
    exact ⟨i,v,w ⟨d,p⟩ e.symm x u⟩
  | add _ _ a b => exact (support u).elim a b
  | mul v _ ih =>
    unfold shift at u
    split at u
    · obtain ⟨i,t,b⟩ := ih u
      exact ⟨i,t,fun r => Nat.le_trans (b r) (increases (f:=id)
        (fun _ _ h => h) (fun _ => Nat.sub_le ..) r)⟩
    contradiction
  | @move d e _ f g _ ih =>
    obtain ⟨y,k,rfl⟩ := of_decide_eq_true u
    obtain ⟨i,t,b⟩ := ih k
    exact ⟨i,t,fun r => Nat.le_trans (b r)
      (increases g (fun j => Nat.le_of_eq (atImage g y j).symm) r)⟩

theorem fit {s n t} (a : Budget n t s) (l : n ≤ t) : Bounds t (mono s) := by
  have u (z : Shape) (p : ∀ j ∈ z, 0 < j ∧ j ≤ n) : z.length ≤ z.sum := by
    induction z with
    | nil => exact Nat.le_refl _
    | cons x z ih =>
      obtain ⟨v,w⟩ := List.forall_mem_cons.mp p
      have := ih w
      rw [List.length_cons,List.sum_cons]
      omega
  refine ⟨Nat.le_trans (u s a.1) (Nat.le_trans a.2 ?_),?_⟩
  · rw [Nat.pow_succ,Nat.pow_two];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul l l)
  intro y e
  have h : y = exponent s := of_decide_eq_true e
  rw [h]
  exact fun i => Nat.le_trans (a.1 _ (List.get_mem s i)).2 l

theorem fromRanks (n) : finish n n - n ≤ run n := by
  obtain ⟨x,g,b⟩ := Abelian.strategy n n
  let s := fun i => x (n+i)
  apply (exactRun n).2
  refine ⟨mono ∘ s,?_⟩
  intro i v
  refine ⟨fit (g (n+i) (by omega) (by omega)) (by omega),?_⟩
  intro e
  have w : (mono (s i)).2 (exponent (s i)) = true := decide_eq_true rfl
  obtain ⟨j,t,z⟩ := inherited e w
  obtain ⟨r,_,h⟩ := b (n+j) (n+i) (by omega) (by omega) (by omega)
  have p : rank r (s j) ≤ rank r (List.ofFn (exponent (s i))) := z r
  rw [rebuild] at p
  exact Nat.not_lt_of_ge p h

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < run n := by
  have t := fromRanks n
  have r := Reactor.payoff h
  omega

end Relabel

theorem fortyFirstLarge : 256 ≤ fortyFirstEntry :=
  Nat.le_trans fortiethLarge (Nat.le_of_lt fortyFirstWins)

namespace PlotScale
theorem fortySecondJump : unit fortyFirstEntry < fortySecondEntry :=
  Relabel.lower (Nat.le_trans (by decide : 4 ≤ 256) fortyFirstLarge)
end PlotScale

theorem fortySecondWins : fortyFirstEntry < fortySecondEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyFirstLarge)) PlotScale.fortySecondJump

end
end TreeColors
