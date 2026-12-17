import ColorSand

namespace TreeColors
noncomputable section
namespace Sand
open Vectors

theorem slope {m u} (h : quiet m u) (i e : Int) (w : e = 1 ∨ e = -1) (k : Nat)
    (g : u (i+e) + k ≤ u i) : triangle k ≤ u i := by
  induction k generalizing i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have p := h (i+e)
    unfold hot at p
    have q : u (i+e+e) + k ≤ u (i+e) := by
      rcases w with rfl|rfl
      · rw [show i+1-1=i by omega] at p
        omega
      rw [show i + -1 + 1 = i by omega] at p
      rw [show i + -1 + -1=i + -1 - 1 by omega]
      omega
    rw [triangle]
    exact Nat.le_trans (Nat.add_le_add_right (ih _ q) _) g

theorem center {m u} (h : quiet m u) : triangle m ≤ u 0 := by
  have p := h 0
  simp only [hot,ite_true] at p
  by_cases g : u (0+1) + m ≤ u 0
  · exact slope h 0 1 (.inl rfl) m g
  exact slope h 0 (-1) (.inr rfl) m (by rw [show (0:Int)+ -1=0-1 by omega];omega)

theorem exactCenter {m u} (h : quiet m u) (v : under m u) : u 0 = triangle m :=
  Nat.le_antisymm (by simpa [cap] using v 0) (center h)

theorem stack {x y} (d k : Nat) (h : x ≤ y) :
    repeatOp (finish d) k x ≤ repeatOp (finish d) k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Ramsey.weak (Series.climbs d) ih

theorem count {m a b u d R} (p : Play m R u a b)
    (h : ∀ i x y, R i x y → 2 ≤ x → finish (d - i.natAbs) x ≤ y) (f : 2 ≤ a) :
    repeatOp (finish d) (triangle m - u 0) a ≤ b := by
  induction p with
  | @stop u a t =>
    rw [Nat.sub_eq_zero_of_le (center t)]
    exact Nat.le_refl _
  | @spill u i a y z _ e _ ih =>
    have s := h i a y e f
    have r : a ≤ y := Nat.le_trans (Nat.le_of_lt (further _ _)) s
    apply Nat.le_trans _ (ih (Nat.le_trans f r))
    by_cases l : i = 0
    · subst i
      simp only [Int.natAbs_zero,Nat.sub_zero] at s
      by_cases g : triangle m ≤ u 0
      · simp only [add,ite_true,Nat.sub_eq_zero_of_le g,
          Nat.sub_eq_zero_of_le (by omega : triangle m ≤ u 0 + 1),repeatOp]
        exact Nat.le_trans (Nat.le_of_lt (further _ _)) s
      simp only [add,ite_true]
      rw [show triangle m-u 0=triangle m-(u 0+1)+1 by omega,turn]
      exact stack d _ s
    rw [show add u i 0 = u 0 by simp [add,Ne.symm l]]
    exact stack d _ (Nat.le_trans (Nat.le_of_lt (further _ _)) s)

theorem enough {m} (e : 2 ≤ m) : m+1 ≤ triangle m := by
  match m with
  | 0 | 1 => omega
  | k+2 =>
    rw [triangle,triangle]
    omega

theorem finalLog {m R a b u} (v : under m u) (p : Play m R u a b) :
    ∃ w, under m w ∧ quiet m w ∧ w 0 = triangle m ∧ ∀ j, u j ≤ w j := by
  induction p with
  | stop h => exact ⟨_,v,h,exactCenter h v,fun _ => Nat.le_refl _⟩
  | @spill u i a b c e _ _ ih =>
    obtain ⟨w,r,t,g,h⟩ := ih (preserve v e)
    refine ⟨w,r,t,g,fun j => Nat.le_trans ?_ (h j)⟩
    unfold add
    split <;> omega

theorem least {m x} (p : runs m m x) : floor m ≤ x :=
  (minimumSpec (done m m)).2 _ p

theorem guarantee {d x y} (p : runs d x y) (h : 2 ≤ x) : finish d x ≤ y := by
  induction d using Nat.strongRecOn generalizing x y with
  | ind d ih =>
    cases d with
    | zero =>
      rw [runs] at p
      exact Nat.le_of_eq p.symm
    | succ d =>
      rw [runs] at p
      have v := count (d:=d) p (fun i _ _ e f => ih (d-i.natAbs) (by omega) e f) h
      rw [show zero 0 = 0 from rfl,Nat.sub_zero] at v
      rw [finish]
      have g : Increases (fun k => repeatOp (finish d) k x) :=
        increasesOfStep (fun _ => further _ _)
      exact Nat.le_trans (Ramsey.weak g (enough h)) v

theorem lower {m} (h : 4 ≤ m) : PlotScale.unit m < floor m :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (Reactor.payoff h))
    (guarantee (achieved m) (by omega))

end Sand

theorem fortyFifthLarge : 256 ≤ fortyFifthEntry :=
  Nat.le_trans fortyFourthLarge (Nat.le_of_lt fortyFifthWins)

namespace PlotScale
theorem fortySixthJump : unit fortyFifthEntry < fortySixthEntry :=
  Sand.lower (Nat.le_trans (by decide) fortyFifthLarge)
end PlotScale

theorem fortySixthWins : fortyFifthEntry < fortySixthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyFifthLarge)) PlotScale.fortySixthJump

end
end TreeColors
