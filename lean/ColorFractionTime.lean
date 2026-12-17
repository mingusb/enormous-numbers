import ColorTickets

namespace TreeColors
noncomputable section
namespace Ratio
open Rewrite Vectors

/-- The last two arguments count units held in stores, ignoring tickets. -/
def Goes (n x y a b : Nat) := ∃ j, Path (Step (engine n)) j x y ∧ b ≤ a+j

theorem Goes.thenDo {n x y z a b c} (p : Goes n x y a b) (q : Goes n y z b c) :
    Goes n x z a c := by
  obtain ⟨i,s,h⟩ := p
  obtain ⟨j,t,l⟩ := q
  exact ⟨i+j,chain s t,by omega⟩

theorem once {n x y a b} (p : Step (engine n) x y) (l : b ≤ a+1) : Goes n x y a b :=
  ⟨1,.via p .stay,l⟩

theorem drain {n i r} (l : i < n) (p : Reserve n i r) (a b) :
    Goes n (hot n i * store n a b r)
      (store n 0 (a+b) (ticket n i ^ (a+1) * r)) (a+b) (a+b) := by
  induction a generalizing b r with
  | zero =>
    rw [Nat.zero_add,Nat.pow_one]
    exact once (quitStep l p b) (by omega)
  | succ a ih =>
    have t := p.put (Nat.le_refl _) (by omega)
    have u := pushStep l p a b
    have v := loopStep l (cleared t a (b+1))
    rw [show a+1+b=a+(b+1) by omega,Nat.pow_succ (ticket n i) (a+1),Nat.mul_assoc]
    exact (once u (b:=a+(b+1)) (by omega)).thenDo
      ((once v (b:=a+(b+1)) (by omega)).thenDo (ih t _))

theorem refill {n i r} (p : Reserve n i r) (a b) :
    Goes n (store n a b r) (store n (a+b) 0 r) (a+b) (a+b) := by
  induction b generalizing a with
  | zero => exact ⟨0,.stay,Nat.le_refl _⟩
  | succ b ih =>
    rw [show a+(b+1) = a+1+b by omega]
    exact (once (backStep p a b) (by omega)).thenDo (ih _)

theorem resolve {n k r} (l : k ≤ n) (p : Reserve n k r) (a : Nat) :
    Goes n (store n a 0 (ticket n k*r)) (store n (finish k a) 0 r) a (finish k a) := by
  induction k generalizing r a with
  | zero => exact once (release p _) (Nat.le_refl _)
  | succ k ih =>
    have s := p.weaken (Nat.le_succ k)
    have loopMany (j b) : Goes n (store n b 0 (ticket n k ^ j * r))
        (store n (repeatOp (finish k) j b) 0 r) b (repeatOp (finish k) j b) := by
      induction j generalizing b with
      | zero =>
        rw [Nat.pow_zero,Nat.one_mul]
        exact ⟨0,.stay,Nat.le_refl _⟩
      | succ j t =>
        rw [Nat.pow_succ',Nat.mul_assoc,turn (finish k)]
        exact (ih (by omega) (s.repeat (by omega) j) _).thenDo (t _)
    have t := (once (handles l p a) (b:=a) (Nat.le_succ a)).thenDo (drain l s a 0)
    have d := refill (s.repeat (by omega) (a+1)) 0 a
    rw [Nat.zero_add] at d
    exact (t.thenDo d).thenDo (loopMany (a+1) a)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < run n := by
  have reserve : Reserve n n 1 := fun _ _ _ => Nat.coprime_one_right _
  obtain ⟨j,path,e⟩ := resolve (Nat.le_refl _) reserve n
  have u : store n n 0 (ticket n n*1) = input n := by simp [store,input]
  rw [u] at path
  have w := (attained n).2 j ⟨_,_,budget n,_,path,terminal _ _⟩
  have l := Reactor.payoff h
  omega

end Ratio

theorem twentyEighthLarge : 256 ≤ twentyEighthEntry :=
  Nat.le_trans twentySeventhLarge (Nat.le_of_lt twentyEighthWins)

namespace PlotScale
theorem twentyNinthJump : unit twentyEighthEntry < twentyNinthEntry :=
  Ratio.lower (Nat.le_trans (by decide : 4 ≤ 256) twentyEighthLarge)
end PlotScale

theorem twentyNinthWins : twentyEighthEntry < twentyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentyEighthLarge)) PlotScale.twentyNinthJump


end
end TreeColors
