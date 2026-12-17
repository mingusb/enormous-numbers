import KineticTableBase

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_Table_Laws {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Table.Laws (A i)) (10000000*u0 + 10000000) := by
  apply Live.bump
  · let h1 := Zone.sim_Table_Base zA
    let h3 := Area.prop.localize h1.plus
    let h4 := h3.here
    let h6 := (zA.down h1).down h3
    let h7 := h6.here
    let h8 := h6.down h6
    let h11 := ((h1.here).down h3).down h6
    let h17 := ((((Live.sim_Table_Base_S h8).call h11).call h7).call ((Live.sim_Table_Base_z h8).call h11)).neg
    let h19 := h8.here
    let h20 := h8.down h8
    let h21 := h20.here
    let h22 := h20.down h20
    let h24 := h11.down h8
    let h25 := h24.down h20
    let h26 := (Live.sim_Table_Base_S h22).call h25
    let h27 := h7.down h8
    let h28 := h27.down h20
    let h31 := h19.down h20
    let h38 := h8.every (h20.every (((h26.call h28).call h21).imp (((h26.call h31).call h21).imp (h28.is h31))))
    let h44 := (Live.sim_Table_Base_z h20).call h24
    let h49 := h8.every ((((((Live.sim_Table_Base_add h20).call h24).call h27).call h44).call h19).imp (h19.is h27))
    let h51 := h22.here
    let h52 := h22.down h22
    let h54 := h25.down h22
    let h56 := h31.down h22
    let h58 := h21.down h22
    let h59 := (((Live.sim_Table_Base_S h52).call h54).call h56).call h58
    let h62 := h28.down h22
    let h66 := h52.here
    let h67 := h52.down h52
    let h69 := h54.down h52
    let h70 := (Live.sim_Table_Base_add h67).call h69
    let h71 := h62.down h52
    let h73 := h56.down h52
    let h79 := h51.down h52
    let h81 := (((h70.call h71).call h73).call h66).and ((((Live.sim_Table_Base_S h67).call h69).call h66).call h79)
    let h84 := h59.imp ((((((Live.sim_Table_Base_add h52).call h54).call h62).call h58).call h51).imp (h52.any h81))
    let h96 := h8.every ((((((Live.sim_Table_Base_mul h20).call h24).call h27).call h44).call h19).imp (h19.is h44))
    let h110 := ((h70.call h66).call h71).call h79
    let h112 := h52.any ((((((Live.sim_Table_Base_mul h67).call h69).call h71).call h73).call h66).and h110)
    let h114 := h59.imp ((((((Live.sim_Table_Base_mul h52).call h54).call h62).call h58).call h51).imp h112)
    let h120 := (h6.every h96).imp ((h6.every (h8.every (h20.every (h22.every h114)))).imp h4)
    let h123 := (h6.every h38).imp ((h6.every h49).imp ((h6.every (h8.every (h20.every (h22.every h84)))).imp h120))
    refine Live.congr (h1.lam (h3.every (((h6.every h17).imp h123).imp h4))) ?_
    intro i
    funext b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Table.Laws (A i) b1) (@TreeColors.Table.Laws.mk (A i) b1)
    intro m r h0
    induction m with
    | @mk x0 x1 x2 x3 x4 x5 => exact h0 @x0 @x1 @x2 @x3 @x4 @x5
  omega

theorem Live.sim_Table_Num {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Table.Num (A i)) (10000000*u0 + 10000000) := by
  apply Live.bump
  · let h6 := (Zone.sim_Table_Base zA).arr ((Area.nat.localize e).arr (zA.arr (Area.prop.localize e)))
    let h8 := zA.down h6
    let h9 := Zone.sim_Table_Base h8
    let h11 := h8.down h9
    let h12 := h11.here
    let h14 := ((h6.here).down h9).down h11
    let h15 := (h9.here).down h11
    let h20 := h11.down h11
    let h23 := h12.is ((Live.sim_Table_Base_z h20).call h15)
    let h27 := Area.nat.localize h11.plus
    let h28 := h27.here
    let h29 := h14.down h27
    let h30 := h15.down h27
    let h34 := h12.down h27
    let h36 := h20.down h27
    let h37 := h36.here
    let h39 := h30.down h36
    let h49 := (((Live.sim_Table_Base_S (h36.down h36)).call h39).call h37).call (h34.down h36)
    let h51 := h36.any (((((h29.down h36).call h39).call (h28.down h36)).call h37).and h49)
    let h55 := h9.every (h11.every (h27.every ((((h29.call h30).call (h28.succ)).call h34).is h51)))
    let h57 := h6.lam ((h9.every (h11.every ((((h14.call h15).call (Live.nat 0 h11.plus)).call h12).is h23))).and h55)
    refine Live.solve h57 ?_
    intro i f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 m a2
      induction m generalizing a2 with
      | zero => rw [TreeColors.Table.Num.eq_1,t0]
      | succ m ih => rw [TreeColors.Table.Num.eq_2,t1]; simp only [ih]
    rintro rfl
    exact ⟨@TreeColors.Table.Num.eq_1 (A i),@TreeColors.Table.Num.eq_2 (A i)⟩
  omega

end
end Kinetic
