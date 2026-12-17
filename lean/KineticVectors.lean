import KineticExtrema

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_Avoid {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Avoid (A i)) (15000*u0 + 15000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h6 := zA.down h3
    let h9 := (Area.nat.localize h3.plus).arr (h6.arr (Area.prop.localize h3.plus))
    let h11 := Area.nat.localize h9.plus
    let h16 := (Area.nat.localize h11.plus).arr ((h6.down h9).down h11)
    let h18 := Area.nat.localize h16.plus
    let h19 := h18.here
    let h23 := ((h11.here).down h16).down h18
    let h29 := (h16.here).down h18
    let h31 := (((((h9.here).down h11).down h16).down h18).call h19).call (h29.call h19)
    let h34 := Area.nat.localize h18.plus
    let h35 := h34.here
    let h36 := Built.lt.localize h34.plus
    let h37 := h19.down h34
    let h48 := h29.down h34
    let h51 := h48.call h35
    let h53 := ((((((((h3.here).down h9).down h11).down h16).down h18).down h34).call (h48.call h37)).call h51).neg
    let h57 := h18.every (h34.every (((h36.call h37).call h35).imp (((h36.call h35).call (h23.down h34)).imp h53)))
    let h60 := h11.lam (h16.lam ((h18.every ((((Built.lt.localize h18.plus).call h19).call h23).imp h31)).and h57))
    exact (h3.lam (h9.lam h60))
  omega

theorem Live.sim_record {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.record (A i)) (200000*u0 + 200000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h6 := zA.down h3
    let h9 := (Area.nat.localize h3.plus).arr (h6.arr (Area.prop.localize h3.plus))
    let h12 := Area.nat.localize h9.plus
    let h16 := (h6.down h9).down h12
    let h17 := (Area.nat.localize h12.plus).arr h16
    let h26 := ((h9.here).down h12).down h17
    let h28 := (h12.here).down h17
    let h29 := (((Live.sim_Avoid (h16.down h17)).call ((((h3.here).down h9).down h12).down h17)).call h26).call h28
    exact (h3.lam (h9.lam ((Built.peak.localize h9.plus).call (h12.lam (h17.any (h29.call (h17.here)))))))
  omega

theorem Built.sim_Vectors_Fits : Built (@TreeColors.Vectors.Fits) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h5 := (h2.bounded).arr (Area.nat.localize h1.plus)
    let h7 := h2.down h5
    let h10 := (h7.bounded).arr (Area.nat.localize h5.plus)
    let h13 := (h7.down h10).bounded
    let h14 := h13.here
    let h21 := ((h10.here).down h13).call h14
    let h23 := h13.every (((Built.le.localize h13.plus).call ((((h5.here).down h10).down h13).call h14)).call h21)
    exact Live.close (h1.lam (h5.lam (h10.lam h23)))
  decide

theorem Built.sim_Vectors_Box : Built (@TreeColors.Vectors.Box) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h1.here).down h3
    let h8 := (h5.bounded).arr (Area.nat.localize h3.plus)
    let h11 := (h5.down h8).bounded
    let h18 := ((h3.here).down h8).down h11
    let h20 := h11.every (((Built.le.localize h11.plus).call (((h8.here).down h11).call (h11.here))).call h18)
    exact Live.close (h1.lam (h3.lam (h8.lam h20)))
  decide

theorem Built.sim_Vectors_run : Built (@TreeColors.Vectors.run) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := (h1.here).down h3
    let h7 := Area.nat.localize h3.plus
    let h12 := (Live.sim_record ((h5.bounded).arr h7)).call ((Built.sim_Vectors_Fits.localize h3.plus).call h5)
    let h20 := ((Built.add.localize h7.plus).call ((h3.here).down h7)).call (h7.here)
    let h24 := h3.lam (h12.call (h7.lam (((Built.sim_Vectors_Box.localize h7.plus).call (h5.down h7)).call h20)))
    exact Live.close (h1.lam h24)
  decide

theorem Built.sim_fourthEntry : Built (@TreeColors.fourthEntry) (20000000000) := by
  apply Built.grow
  · let h2 := Built.third.localize (fun _ : Unit => digit 0)
    exact Live.close (((Built.sim_Vectors_run.localize (fun _ : Unit => digit 0)).call h2).call h2)
  decide

end
end Kinetic
