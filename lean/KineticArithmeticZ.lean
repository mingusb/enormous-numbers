import KineticSigned

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem addOp (a b : Nat) : Nat.add a b = a + b := rfl
theorem mulOp (a b : Nat) : Nat.mul a b = a * b := rfl
theorem subOp (a b : Nat) : Nat.sub a b = a - b := rfl

theorem Built.difference : Built (@difference) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.here
    let h7 := (h1.here).down h3
    let h10 := Built.sub.localize h3.plus
    let h13 := (Built.sim_Int_ofNat.localize h3.plus).call ((h10.call h7).call h4)
    let h19 := (h10.call ((h10.call h4).call h7)).call (Live.nat 1 h3.plus)
    let h20 := (Built.sim_Int_negSucc.localize h3.plus).call h19
    refine Live.close (Live.congr (h1.lam (h3.lam ((((Built.upto.localize h3.plus).call h4).call h7).ite h13 h20))) ?_)
    intro _
    funext a b
    change (if b ≤ a then ((a - b : Nat) : Int) else Int.negSucc (b - a - 1)) = (a : Int) - b
    split <;> omega
  decide

theorem Built.int_add : Built ((fun x y : Int => x + y)) (100000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h17 := Built.difference.localize h11.plus
    let h20 := (((h5.here).down h7).down h9).down h11
    let h23 := ((h7.here).down h9).down h11
    let h26 := (h9.here).down h11
    let h28 := (h17.call h26).call h12
    let h30 := Built.add.localize h11.plus
    let h36 := (h17.call ((h30.call h20).call h26)).call ((h30.call h23).call h12)
    let h37 := (((((((h3.here).down h5).down h7).down h9).down h11).call ((h17.call h20).call h23)).call h28).is h36
    refine Live.close (Live.solve (h3.lam (h5.every (h7.every (h9.every (h11.every h37))))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x y
      obtain ⟨a,b,rfl⟩ := differenceAll x
      obtain ⟨c,d,rfl⟩ := differenceAll y
      rw [h]
      simp only [Kinetic.difference,addOp]; omega
    rintro rfl a b c d
    simp only [Kinetic.difference,addOp]; omega
  decide

theorem Built.int_sub : Built ((fun x y : Int => x - y)) (100000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h17 := Built.difference.localize h11.plus
    let h20 := (((h5.here).down h7).down h9).down h11
    let h23 := ((h7.here).down h9).down h11
    let h26 := (h9.here).down h11
    let h28 := (h17.call h26).call h12
    let h30 := Built.add.localize h11.plus
    let h36 := (h17.call ((h30.call h20).call h12)).call ((h30.call h23).call h26)
    let h37 := (((((((h3.here).down h5).down h7).down h9).down h11).call ((h17.call h20).call h23)).call h28).is h36
    refine Live.close (Live.solve (h3.lam (h5.every (h7.every (h9.every (h11.every h37))))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x y
      obtain ⟨a,b,rfl⟩ := differenceAll x
      obtain ⟨c,d,rfl⟩ := differenceAll y
      rw [h]
      simp only [Kinetic.difference,addOp]; omega
    rintro rfl a b c d
    simp only [Kinetic.difference,addOp]; omega
  decide

theorem Built.int_mul : Built ((fun x y : Int => x * y)) (100000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h17 := Built.difference.localize h11.plus
    let h20 := (((h5.here).down h7).down h9).down h11
    let h23 := ((h7.here).down h9).down h11
    let h26 := (h9.here).down h11
    let h28 := (h17.call h26).call h12
    let h30 := Built.add.localize h11.plus
    let h31 := Built.mul.localize h11.plus
    let h32 := h31.call h20
    let h35 := h31.call h23
    let h42 := (h30.call (h32.call h12)).call (h35.call h26)
    let h43 := (h17.call ((h30.call (h32.call h26)).call (h35.call h12))).call h42
    let h44 := (((((((h3.here).down h5).down h7).down h9).down h11).call ((h17.call h20).call h23)).call h28).is h43
    refine Live.close (Live.solve (h3.lam (h5.every (h7.every (h9.every (h11.every h44))))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x y
      obtain ⟨a,b,rfl⟩ := differenceAll x
      obtain ⟨c,d,rfl⟩ := differenceAll y
      rw [h]
      simp only [Kinetic.difference,addOp,mulOp,Int.natCast_add,Int.natCast_mul,Int.sub_mul,Int.mul_sub]; omega
    rintro rfl a b c d
    simp only [Kinetic.difference,addOp,mulOp,Int.natCast_add,Int.natCast_mul,Int.sub_mul,Int.mul_sub]; omega
  decide

theorem Built.int_neg : Built ((fun x : Int => -x)) (100000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h10 := Built.difference.localize h6.plus
    let h11 := (h4.here).down h6
    let h18 := h6.every (((((h2.here).down h4).down h6).call ((h10.call h11).call h7)).is ((h10.call h7).call h11))
    refine Live.close (Live.solve (h2.lam (h4.every h18)) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x
      obtain ⟨a,b,rfl⟩ := differenceAll x
      rw [h]
      simp only [Kinetic.difference]; omega
    rintro rfl a b
    simp only [Kinetic.difference]; omega
  decide

theorem Built.int_abs : Built (Int.natAbs) (100000000000) := by
  apply Built.grow
  · let h3 := (Area.int.localize (fun _ : Unit => digit 0)).arr (Area.nat.localize (fun _ : Unit => digit 0))
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h12 := (h5.here).down h7
    let h17 := Built.sub.localize h7.plus
    let h23 := ((Built.add.localize h7.plus).call ((h17.call h12).call h8)).call ((h17.call h8).call h12)
    let h24 := ((((h3.here).down h5).down h7).call (((Built.difference.localize h7.plus).call h12).call h8)).is h23
    refine Live.close (Live.solve (h3.lam (h5.every (h7.every h24))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x
      obtain ⟨a,b,rfl⟩ := differenceAll x
      rw [h]
      simp only [Kinetic.difference,subOp,addOp]; omega
    rintro rfl a b
    simp only [Kinetic.difference,subOp,addOp]; omega
  decide

theorem Built.int_upto : Built ((fun x y : Int => x ≤ y)) (100000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h18 := Built.difference.localize h12.plus
    let h21 := (((h6.here).down h8).down h10).down h12
    let h24 := ((h8.here).down h10).down h12
    let h27 := (h10.here).down h12
    let h29 := (h18.call h27).call h13
    let h32 := Built.add.localize h12.plus
    let h38 := ((Built.upto.localize h12.plus).call ((h32.call h21).call h13)).call ((h32.call h27).call h24)
    let h39 := (((((((h4.here).down h6).down h8).down h10).down h12).call ((h18.call h21).call h24)).call h29).is h38
    refine Live.close (Live.solve (h4.lam (h6.every (h8.every (h10.every (h12.every h39))))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x y
      obtain ⟨a,b,rfl⟩ := differenceAll x
      obtain ⟨c,d,rfl⟩ := differenceAll y
      rw [h]
      simp only [Kinetic.difference,addOp]; apply propext; omega
    rintro rfl a b c d
    simp only [Kinetic.difference,addOp]; apply propext; omega
  decide

theorem Built.int_less : Built ((fun x y : Int => x < y)) (100000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h13 := h12.here
    let h18 := Built.difference.localize h12.plus
    let h21 := (((h6.here).down h8).down h10).down h12
    let h24 := ((h8.here).down h10).down h12
    let h27 := (h10.here).down h12
    let h29 := (h18.call h27).call h13
    let h32 := Built.add.localize h12.plus
    let h38 := ((Built.less.localize h12.plus).call ((h32.call h21).call h13)).call ((h32.call h27).call h24)
    let h39 := (((((((h4.here).down h6).down h8).down h10).down h12).call ((h18.call h21).call h24)).call h29).is h38
    refine Live.close (Live.solve (h4.lam (h6.every (h8.every (h10.every (h12.every h39))))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x y
      obtain ⟨a,b,rfl⟩ := differenceAll x
      obtain ⟨c,d,rfl⟩ := differenceAll y
      rw [h]
      simp only [Kinetic.difference,addOp]; apply propext; omega
    rintro rfl a b c d
    simp only [Kinetic.difference,addOp]; apply propext; omega
  decide

end
end Kinetic
