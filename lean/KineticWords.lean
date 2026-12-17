import KineticMember

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_Embeds {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Embeds (A i)) (120*u0+10000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h5 := zA.down h3
    let h6 := h5.list
    let h8 := h5.down h6
    let h9 := h8.list
    let h11 := h8.down h9
    let h12 := h11.list
    let h15 := h12.arr (h12.arr (Area.prop.localize h9.plus))
    let h16 := h15.here
    let h17 := h11.down h15
    let h18 := Live.nil h17
    let h21 := h17.here
    let h22 := h17.down h17
    let h23 := h22.list
    let h25 := h22.down h23
    let h26 := h25.list
    let h27 := h26.here
    let h28 := h16.down h17
    let h32 := ((h28.down h23).down h26).call ((h23.here).down h26)
    let h41 := (h32.call h27).imp (h32.call (((Live.cons (h25.down h26)).call ((h21.down h23).down h26)).call h27))
    let h46 := h22.down h22
    let h47 := h46.list
    let h49 := h46.down h47
    let h50 := h49.list
    let h51 := h50.here
    let h61 := ((h21.down h22).down h47).down h50
    let h62 := ((((((((h3.here).down h6).down h9).down h15).down h17).down h22).down h47).down h50).call h61
    let h64 := ((h22.here).down h47).down h50
    let h68 := ((h28.down h22).down h47).down h50
    let h69 := (h47.here).down h50
    let h73 := Live.cons (h49.down h50)
    let h80 := ((h68.call h69).call h51).imp ((h68.call ((h73.call h61).call h69)).call ((h73.call h64).call h51))
    let h90 := (h16.call (((h6.here).down h9).down h15)).call ((h9.here).down h15)
    let h91 := (h17.every (h22.every (h47.every (h50.every ((h62.call h64).imp h80))))).imp h90
    let h95 := h9.lam (h15.every (((h16.call h18).call h18).imp ((h17.every (h23.every (h26.every h41))).imp h91)))
    refine Live.congr (h3.lam (h6.lam h95)) ?_
    intro i
    funext b1 b2 b3
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Embeds (A i) b1) (@TreeColors.Embeds.nil (A i) b1) (@TreeColors.Embeds.drop (A i)
        b1) (@TreeColors.Embeds.keep (A i) b1)
    intro m r h0 h1 h2
    induction m with
    | @nil => exact h0
    | @drop x0 x1 x2 _x3 ih0 => exact h1 x0 x1 x2 ih0
    | @keep x0 x1 x2 x3 x4 _x5 ih0 => exact h2 x0 x1 x2 x3 x4 ih0
  omega

theorem Built.sim_Words_Fits : Built (@TreeColors.Words.Fits) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h11 := h1.lam (h4.lam (((Built.le.localize h4.plus).call ((h1.here).down h4)).call (h4.here)))
    exact Live.close ((Live.sim_Embeds h1).call h11)
  decide

theorem Built.sim_Words_Small : Built (@TreeColors.Words.Small) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h5 := h4.here
    let h7 := Area.nat.localize h4.plus
    let h11 := (h1.here).down h4
    let h13 := h7.here
    let h22 := ((Built.le.localize h7.plus).call h13).call (h11.down h7)
    let h24 := h7.every ((((Live.mem (Area.nat.localize h7.plus)).call (h5.down h7)).call h13).imp h22)
    exact Live.close (h1.lam (h4.lam ((((Built.le.localize h4.plus).call ((Live.length h7).call h5)).call h11).and h24)))
  decide

theorem Built.sim_Words_run : Built (@TreeColors.Words.run) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h13 := ((Built.add.localize h3.plus).call ((h1.here).down h3)).call (h3.here)
    let h15 := h3.lam ((Built.sim_Words_Small.localize h3.plus).call h13)
    exact Live.close (h1.lam (((Live.sim_record (h3.list)).call (Built.sim_Words_Fits.localize h1.plus)).call h15))
  decide

theorem Built.sim_fifthEntry : Built (@TreeColors.fifthEntry) (100000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fourthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Words_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

end
end Kinetic
