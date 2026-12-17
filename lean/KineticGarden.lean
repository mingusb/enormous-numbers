import KineticPlant

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Garden_Fits : Built (@TreeColors.Garden.Fits) (1000000) := by
  apply Built.grow
  · let h1 := Area.sim_Garden_Plant.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Garden_Plant.localize h1.plus
    let h5 := Area.sim_Garden_Plant.localize h3.plus
    let h8 := h5.arr (h5.arr (Area.prop.localize h3.plus))
    let h9 := h8.here
    let h10 := Area.sim_Garden_Plant.localize h8.plus
    let h12 := Area.sim_Garden_Plant.localize h10.plus
    let h14 := Area.nat.localize h12.plus
    let h17 := (Area.sim_Garden_Plant.localize h14.plus).list
    let h18 := h17.here
    let h23 := ((h12.here).down h14).down h17
    let h32 := ((((h9.down h10).down h12).down h14).down h17).call ((((h10.here).down h12).down h14).down h17)
    let h38 := h32.call (((Built.sim_Garden_Plant_root.localize h17.plus).call ((h14.here).down h17)).call h18)
    let h40 := (((Live.mem (Area.sim_Garden_Plant.localize h17.plus)).call h18).call h23).imp ((h32.call h23).imp h38)
    let h45 := Area.nat.localize h8.plus
    let h47 := Area.nat.localize h45.plus
    let h50 := (Area.sim_Garden_Plant.localize h47.plus).list
    let h53 := (Area.sim_Garden_Plant.localize h50.plus).list
    let h54 := h53.here
    let h58 := (((h45.here).down h47).down h50).down h53
    let h61 := ((h47.here).down h50).down h53
    let h68 := (((h9.down h45).down h47).down h50).down h53
    let h70 := (h50.here).down h53
    let h73 := Built.sim_Garden_Plant_root.localize h53.plus
    let h79 := (h68.call ((h73.call h58).call h70)).call ((h73.call h61).call h54)
    let h80 := ((((Live.sim_Embeds (Area.sim_Garden_Plant.localize h53.plus)).call h68).call h70).call h54).imp h79
    let h84 := h47.every (h50.every (h53.every ((((Built.le.localize h53.plus).call h58).call h61).imp h80)))
    let h91 := (h45.every h84).imp ((h9.call (((h1.here).down h3).down h8)).call ((h3.here).down h8))
    refine Live.close (Live.congr (h1.lam (h3.lam (h8.every ((h10.every (h12.every (h14.every (h17.every h40)))).imp h91)))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Garden.Fits) (@TreeColors.Garden.Fits.dive) (@TreeColors.Garden.Fits.meet)
    intro m r h0 h1
    exact TreeColors.Garden.Fits.rec
      (motive_1:=fun a b _ => r a b)
      (motive_2:=fun u v _ => TreeColors.Embeds r u v)
      (fun p _ ih => h0 _ _ _ _ p ih)
      (fun w _ ih => h1 _ _ _ _ w ih)
      .nil (fun _ q => .drop q) (fun _ _ a b => .keep a b) m
  decide

theorem Live.sim_words {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.words (A i)) (100000000000*u0 + 100000000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h5 := h1.arr ((Area.nat.localize e).arr (h1.list))
    let h7 := zA.down h5
    let h8 := h7.list
    let h9 := h8.here
    let h10 := (h5.here).down h8
    let h14 := h7.down h8
    let h15 := h14.list
    let h20 := ((Live.cons h15).call (Live.nil h14)).call (Live.nil h15)
    let h23 := Area.nat.localize h8.plus
    let h24 := h23.here
    let h25 := h10.down h23
    let h26 := h9.down h23
    let h30 := h14.down h23
    let h31 := h30.list
    let h37 := h30.down h30
    let h38 := h37.list
    let h47 := ((h25.down h30).call (h26.down h30)).call (h24.down h30)
    let h49 := h30.lam (((Live.map h38 h38).call ((Live.cons h37).call (h30.here))).call h47)
    let h52 := ((Live.cons h31).call (Live.nil h30)).call (((Live.flatMap h30 h31).call h49).call h26)
    let h55 := h8.every (h23.every (((h25.call h26).call (h24.succ)).is h52))
    refine Live.solve (h5.lam ((h8.every (((h10.call h9).call (Live.nat 0 h8.plus)).is h20)).and h55)) ?_
    intro i f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.words.eq_1,t0]
      | succ m ih => rw [TreeColors.words.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.words.eq_1 (A i),@TreeColors.words.eq_2 (A i)⟩
  omega

theorem Built.sim_Garden_pool : Built (@TreeColors.Garden.pool) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := h1.arr (h1.arr ((Area.sim_Garden_Plant.localize (fun _ : Unit => digit 0)).list))
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h9 := (h5.here).down h7
    let h15 := ((h9.call h8).call (Live.nat 0 h7.plus)).is (Live.nil (Area.sim_Garden_Plant.localize h7.plus))
    let h17 := Area.nat.localize h7.plus
    let h18 := h17.here
    let h19 := h9.down h17
    let h20 := h8.down h17
    let h24 := Area.nat.localize h17.plus
    let h28 := Area.sim_Garden_Plant.localize h24.plus
    let h33 := (Live.map (h28.list) h28).call ((Built.sim_Garden_Plant_root.localize h24.plus).call (h24.here))
    let h36 := h20.down h24
    let h42 := h33.call (((Live.sim_words h28).call (((h19.down h24).call h36).call (h18.down h24))).call h36)
    let h49 := ((Built.add.localize h17.plus).call h20).call (Live.nat 1 h17.plus)
    let h50 := (Built.range.localize h17.plus).call h49
    let h51 := ((Live.flatMap h24 (Area.sim_Garden_Plant.localize h17.plus)).call (h24.lam h42)).call h50
    refine Live.close (Live.solve (h5.lam ((h7.every h15).and (h7.every (h17.every (((h19.call h20).call (h18.succ)).is h51))))) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m
      induction m with
      | zero => rw [TreeColors.Garden.pool.eq_1,t0]
      | succ m ih => rw [TreeColors.Garden.pool.eq_2,t1,ih]
    rintro rfl
    exact ⟨@TreeColors.Garden.pool.eq_1,@TreeColors.Garden.pool.eq_2⟩
  decide

theorem Built.sim_Garden_Allowed : Built (@TreeColors.Garden.Allowed) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Garden_Plant.localize h1.plus
    let h8 := (h1.here).down h3
    let h10 := ((Built.sim_Garden_pool.localize h3.plus).call h8).call h8
    exact Live.close (h1.lam (h3.lam (((Live.mem (Area.sim_Garden_Plant.localize h3.plus)).call h10).call (h3.here))))
  decide

theorem Built.sim_Garden_run : Built (@TreeColors.Garden.run) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Live.sim_record (Area.sim_Garden_Plant.localize h1.plus)).call (Built.sim_Garden_Fits.localize h1.plus)
    let h7 := Area.nat.localize h1.plus
    let h13 := ((Built.add.localize h7.plus).call ((h1.here).down h7)).call (h7.here)
    exact Live.close (h1.lam (h6.call (h7.lam ((Built.sim_Garden_Allowed.localize h7.plus).call h13))))
  decide

theorem Built.sim_sixthEntry : Built (@TreeColors.sixthEntry) (10000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fifthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Garden_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

end
end Kinetic
