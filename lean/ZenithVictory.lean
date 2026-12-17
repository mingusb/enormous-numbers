import ZenithGrowth
import ColorGallery

namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

attribute [local irreducible] Galleries.depth Galleries.backgrounds Exchanges.rounds
  hundredSecondEntry hundredThirdEntry

theorem hundredThirdArea {B l} (a : Galleries.diagram B) (s : Galleries.lists B l) :
    Galleries.attained B l.length := Galleries.area a s

theorem hundredThirdGrid (n) :
    Galleries.attained (fun c => c.1 < n ∧ c.2 < n) (n*n) := by
  rw [← Galleries.gridArea]
  refine Galleries.area ⟨?_,n,fun _ h => h⟩ ⟨Galleries.noCopies (Galleries.ordered n),
    fun _ => Galleries.inGrid⟩
  exact fun h a b => ⟨Nat.lt_of_le_of_lt a h.1,Nat.lt_of_le_of_lt b h.2⟩

theorem hundredThirdFinite (k) : Galleries.small (Galleries.printAt k) := Galleries.finite _ k

theorem hundredThirdOptimum :
    Galleries.possible Galleries.backgrounds Galleries.solid Galleries.depth hundredThirdEntry ∧
    ∀ m, Galleries.possible Galleries.backgrounds Galleries.solid Galleries.depth m →
      m ≤ hundredThirdEntry := by
  unfold hundredThirdEntry Galleries.score
  exact Galleries.optimum _ _ _

theorem hundredThirdBudget : 1+2*Exchanges.rounds+2 ≤ Galleries.depth := Galleries.enough

theorem hundredThirdSimulation (k) :
    Galleries.copies (1+2*k) (Exchanges.tests k) := Galleries.layoutTests k

theorem hundredThirdSquare :
    ∃ y, hundredSecondEntry ≤ y ∧ (Zenith.limit y+1)^2 ≤ hundredThirdEntry := by
  unfold hundredThirdEntry
  exact Galleries.exceeds Zenith.encoded

theorem hundredThirdScale {p x} (a : Chime.fast p) (h : 256 ≤ x) :
    2 * Apogee.tune p x < Zenith.flight p x := Zenith.stronger a h

namespace Summit

def rank103 := Zenith.flight (step (count rank102))

theorem doubleRow103 {x} (h : 256 ≤ x) : 2*step (count rank102) x < rank103 x :=
  Zenith.swift _ (Chime.rowSpeed rank102) _ h

theorem beyond103 {x} (h : 256 ≤ x) : step (count rank102) x < rank103 x := by
  have := doubleRow103 h
  omega

theorem higher103 : Higher rank102 rank103 := by
  intro x h
  have := doubleRow103 h
  have := indexUnder rank102 h
  omega

theorem area103 {x} (w : fits x hundredSecondEntry) :
    (2^(step (count rank103) x)+2)^2 ≤ hundredThirdEntry := by
  obtain ⟨y,a,e⟩ := hundredThirdSquare
  have b := Zenith.measure ⟨w.1,Nat.le_trans w.2 a⟩
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ b) 2) e

theorem terrace (n : Nat) : n < (n+2)^2 := by
  rw [Nat.pow_two]
  exact Nat.lt_of_lt_of_le (by omega : n < n+2) (Nat.le_mul_of_pos_left _ (by omega))

theorem measured103 {x} (w : fits x hundredSecondEntry) :
    2^(step (count rank103) x) < hundredThirdEntry :=
  Nat.lt_of_lt_of_le (terrace _) (area103 w)

theorem transfer103 {x} (w : fits x hundredSecondEntry) :
    fits (step (count rank103) x) hundredThirdEntry ∧
    step (count rank103) x < hundredThirdEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured103 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank103 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem hundredThirdJump :
    repeatOp unit (Summit.count Summit.rank103 hundredSecondEntry) hundredSecondEntry < hundredThirdEntry :=
  (Summit.transfer103 ⟨hundredSecondLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredThirdWins : hundredSecondEntry < hundredThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredSecondLarge))
    (Fresh.single hundredSecondLarge PlotScale.hundredThirdJump)

theorem hundredThirdWider : Altitude.Wider hundredFirstEntry hundredSecondEntry hundredThirdEntry :=
  Fresh.shift hundredFirstLarge hundredSecondWins (Fresh.single hundredSecondLarge PlotScale.hundredThirdJump)

theorem hundredThirdLarge : 256 ≤ hundredThirdEntry :=
  Nat.le_trans hundredSecondLarge (Nat.le_of_lt hundredThirdWins)

end
end TreeColors
