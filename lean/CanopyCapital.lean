import CanopyProjection
import CanopyBudget
import ColorCanopy

namespace TreeColors
set_option exponentiation.threshold 512
open ArrowRows Canopy
noncomputable section
attribute [local irreducible] hundredThirdEntry hundredFourthEntry Canopy.fuel Canopy.reserve
  Canopy.spectrum Nova.limit Galleries.depth Galleries.backgrounds Galleries.swatches
  Canopy.duration Canopy.instruments Canopy.prime

theorem hundredFourthIgnition :
    ∃ y, hundredThirdEntry ≤ y ∧
      Canopy.tower (Nova.limit y+2) 1 < Canopy.fuel 3 := by
  obtain ⟨p,k,t,a,r,u⟩ := Canopy.Bridge.fullRow
  have e := Canopy.Bridge.chargeAt (w:=Canopy.fuel 2) (p:=p) (k:=k) Canopy.awake t a r
  refine ⟨_,u,?_⟩
  have h := Nat.lt_of_le_of_lt
    (tower_order _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (lit.tall _))) e
  rw [show (3 : Nat) = 2+1 from rfl,Canopy.fuel]
  exact h

theorem hundredFourthScale {p x} (a : Chime.fast p) (h : 256 ≤ x) :
    2 * Zenith.flight p x < Nova.tune p x := Nova.stronger a h

namespace Summit

def rank104 := Nova.tune (step (count rank103))

theorem doubleRow104 {x} (h : 256 ≤ x) : 2*step (count rank103) x < rank104 x :=
  Nova.swift _ (Chime.rowSpeed rank103) _ h

theorem beyond104 {x} (h : 256 ≤ x) : step (count rank103) x < rank104 x := by
  have := doubleRow104 h
  omega

theorem higher104 : Higher rank103 rank104 := by
  intro x h
  have := doubleRow104 h
  have := indexUnder rank103 h
  omega

theorem provision104 {x} (w : fits x hundredThirdEntry) :
    2^(step (count rank104) x) < reserve 0 := by
  obtain ⟨y,a,h⟩ := hundredFourthIgnition
  have e : 2^(step (count rank104) x) < Nova.limit y :=
    Nova.measure ⟨w.1,Nat.le_trans w.2 a⟩
  have v := Nat.le_trans (Nat.le_add_right (Nova.limit y) 2) (tower_high _ 1)
  exact Nat.lt_trans (Nat.lt_of_lt_of_le e v) (Nat.lt_trans h funded_start)

theorem threshold104 : 2^512 ≤ reserve 0 := by
  have a := rowDoubles rank104 hundredThirdLarge
  have h : 512 ≤ step (count rank104) hundredThirdEntry :=
    Nat.le_trans (Nat.mul_le_mul_left 2 hundredThirdLarge) (Nat.le_of_lt a)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    (Nat.le_of_lt (provision104 ⟨hundredThirdLarge,Nat.le_refl _⟩))

end Summit
end
end TreeColors
