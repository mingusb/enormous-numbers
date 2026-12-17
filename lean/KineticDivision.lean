import KineticReaders

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.div : Built ((fun a b : Nat => a / b)) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h9 := Live.nat 0 h7.plus
    let h13 := (h5.here).down h7
    let h15 := ((((h3.here).down h5).down h7).call h13).call h8
    let h18 := Built.less.localize h7.plus
    let h22 := Built.mul.localize h7.plus
    let h33 := (h22.call (((Built.add.localize h7.plus).call h15).call (Live.nat 1 h7.plus))).call h8
    let h35 := (((Built.upto.localize h7.plus).call ((h22.call h15).call h8)).call h13).and ((h18.call h13).call h33)
    refine Live.close (Live.solve (h3.lam (h5.every (h7.every (((h8.is h9).imp (h15.is h9)).and (((h18.call h9).call h8).imp h35))))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x y
      by_cases w : y = 0
      · subst y;exact (Nat.div_zero x).trans ((h x 0).1 rfl).symm
      have v := (h x y).2 (Nat.pos_of_ne_zero w)
      exact Nat.div_eq_of_lt_le v.1 v.2
    rintro rfl x y
    refine ⟨fun q => by subst y;exact Nat.div_zero x,fun q => ⟨Nat.div_mul_le_self _ _,?_⟩⟩
    exact (Nat.div_lt_iff_lt_mul q).mp (Nat.lt_succ_self _)
  decide

theorem Built.dvd : Built ((fun a b : Nat => a ∣ b)) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h12 := ((Built.mul.localize h5.plus).call (((h1.here).down h3).down h5)).call (h5.here)
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.any (((h3.here).down h5).is h12)))) ?_)
    intro _;rfl
  decide

theorem Built.mod : Built ((fun a b : Nat => a % b)) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.here
    let h6 := (h1.here).down h3
    let h13 := ((Built.mul.localize h3.plus).call h4).call (((Built.div.localize h3.plus).call h6).call h4)
    refine Live.close (Live.congr (h1.lam (h3.lam (((Built.sub.localize h3.plus).call h6).call h13))) ?_)
    intro _; funext a b;exact Nat.mod_eq_sub_mul_div.symm
  decide

theorem Built.testBit : Built (@Nat.testBit) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h10 := Live.nat 2 h3.plus
    let h12 := ((Built.power.localize h3.plus).call h10).call (h3.here)
    let h14 := (Built.mod.localize h3.plus).call (((Built.div.localize h3.plus).call ((h1.here).down h3)).call h12)
    refine Live.close (Live.congr (h1.lam (h3.lam (((h14.call h10).is (Live.nat 1 h3.plus)).decideProp))) ?_)
    intro _;funext a b;rw [Nat.testBit_eq_decide_div_mod_eq]
  decide

theorem Built.ble : Built (@Nat.ble) (10000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h11 := h1.lam (h3.lam ((((Built.upto.localize h3.plus).call ((h1.here).down h3)).call (h3.here)).decideProp))
    refine Live.close (Live.congr h11 ?_)
    intro _;funext a b;dsimp only;apply Bool.eq_iff_iff.mpr;simp
  decide

end
end Kinetic
