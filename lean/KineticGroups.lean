import KineticCoordinates

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_ListGroup_Valid : Built (@TreeColors.ListGroup.Valid) (10000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h5 := (Area.nat.localize h2.plus).list
    let h8 := (Area.nat.localize h5.plus).list
    let h11 := h8.arr (h8.arr (Area.prop.localize h5.plus))
    let h12 := h11.here
    let h13 := Area.nat.localize h11.plus
    let h14 := Live.nil h13
    let h18 := Area.nat.localize h13.plus
    let h21 := (Area.nat.localize h18.plus).list
    let h24 := (Area.nat.localize h21.plus).list
    let h25 := h24.here
    let h28 := ((h18.here).down h21).down h24
    let h35 := (((h13.here).down h18).down h21).down h24
    let h36 := ((Built.power.localize h24.plus).call (Live.nat 2 h24.plus)).call h35
    let h41 := (((h12.down h13).down h18).down h21).down h24
    let h42 := (h21.here).down h24
    let h46 := Live.cons (Area.nat.localize h24.plus)
    let h53 := ((h41.call h42).call h25).imp ((h41.call ((h46.call h35).call h42)).call ((h46.call h28).call h25))
    let h57 := h18.every (h21.every (h24.every ((((Built.less.localize h24.plus).call h28).call h36).imp h53)))
    let h64 := (h13.every h57).imp ((h12.call (((h2.here).down h5).down h11)).call ((h5.here).down h11))
    refine Live.close (Live.congr (h2.lam (h5.lam (h11.every (((h12.call h14).call h14).imp h64)))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.ListGroup.Valid) (@TreeColors.ListGroup.Valid.unit) (@TreeColors.ListGroup.Valid.put)
    intro m r h0 h1
    induction m with
    | @unit => exact h0
    | @put x0 x1 x2 x3 x4 _x5 ih0 => exact h1 x0 x1 x2 x3 x4 ih0
  decide

theorem Built.sim_ListGroup_join : Built (@TreeColors.ListGroup.join) (10000000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h5 := h2.arr (h2.arr (h2.arr h2))
    let h6 := h5.here
    let h7 := Area.nat.localize h5.plus
    let h10 := (Area.nat.localize h7.plus).list
    let h12 := Area.nat.localize h10.plus
    let h15 := (Area.nat.localize h12.plus).list
    let h17 := Area.nat.localize h15.plus
    let h20 := (Area.nat.localize h17.plus).list
    let h21 := h20.here
    let h27 := (((((h6.down h7).down h10).down h12).down h15).down h17).down h20
    let h29 := Live.cons (Area.nat.localize h20.plus)
    let h34 := (((((h7.here).down h10).down h12).down h15).down h17).down h20
    let h39 := ((((h10.here).down h12).down h15).down h17).down h20
    let h44 := (((h12.here).down h15).down h17).down h20
    let h47 := ((h15.here).down h17).down h20
    let h50 := (h17.here).down h20
    let h53 := ((h27.call ((h29.call h34).call h39)).call ((h29.call h44).call h47)).call ((h29.call h50).call h21)
    let h62 := ((Built.power.localize h20.plus).call (Live.nat 2 h20.plus)).call h34
    let h63 := ((Built.mod.localize h20.plus).call (((Built.add.localize h20.plus).call h44).call h50)).call h62
    let h72 := h15.every (h17.every (h20.every (h53.is ((h29.call h63).call (((h27.call h39).call h47).call h21)))))
    let h76 := h7.list
    let h79 := (Area.nat.localize h76.plus).list
    let h82 := (Area.nat.localize h79.plus).list
    let h83 := h82.here
    let h84 := Area.nat.localize h82.plus
    let h87 := (Area.nat.localize h84.plus).list
    let h89 := Area.nat.localize h87.plus
    let h92 := (Area.nat.localize h89.plus).list
    let h94 := Area.nat.localize h92.plus
    let h97 := (Area.nat.localize h94.plus).list
    let h100 := ((h76.here).down h79).down h82
    let h108 := Live.cons (Area.nat.localize h97.plus)
    let h118 := ((((h87.here).down h89).down h92).down h94).down h97
    let h119 := (h108.call ((((((h84.here).down h87).down h89).down h92).down h94).down h97)).call h118
    let h121 := (h79.here).down h82
    let h134 := (h108.call ((((h89.here).down h92).down h94).down h97)).call (((h92.here).down h94).down h97)
    let h144 := (h108.call ((h94.here).down h97)).call (h97.here)
    let h147 := (((((((h83.down h84).down h87).down h89).down h92).down h94).down h97).is h144).imp (Live.no h97.plus)
    let h148 := (((((((h121.down h84).down h87).down h89).down h92).down h94).down h97).is h134).imp h147
    let h150 := h97.every ((((((((h100.down h84).down h87).down h89).down h92).down h94).down h97).is h119).imp h148)
    let h163 := ((((((h6.down h76).down h79).down h82).call h100).call h121).call h83).is (Live.nil h84)
    let h166 := h79.every (h82.every ((h84.every (h87.every (h89.every (h92.every (h94.every h150))))).imp h163))
    refine Live.close (Live.solve (h5.lam ((h7.every (h10.every (h12.every h72))).and (h76.every h166))) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext s u v
      induction s generalizing u v with
      | nil => symm;apply b;intros;contradiction
      | cons n s ih =>
        cases u with
        | nil => symm;apply b;intros;contradiction
        | cons x u =>
          cases v with
          | nil => symm;apply b;intros;contradiction
          | cons y v => rw [TreeColors.ListGroup.join,a,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.ListGroup.join.eq_1,@TreeColors.ListGroup.join.eq_2⟩
  decide

theorem Built.sim_ListGroup_Fits : Built (@TreeColors.ListGroup.Fits) (1000000000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h5 := (Area.nat.localize h2.plus).list
    let h8 := (Area.nat.localize h5.plus).list
    let h9 := h8.arr h8
    let h10 := h9.here
    let h11 := Area.nat.localize h9.plus
    let h12 := Live.replicate h11
    let h13 := Live.length h11
    let h15 := ((h2.here).down h5).down h9
    let h18 := Live.nat 0 h9.plus
    let h21 := (h5.here).down h9
    let h26 := h11.list
    let h27 := h26.here
    let h28 := Built.sim_ListGroup_Valid.localize h26.plus
    let h29 := h15.down h26
    let h32 := h21.down h26
    let h34 := h10.down h26
    let h40 := (Area.nat.localize h26.plus).list
    let h41 := h40.here
    let h43 := h29.down h40
    let h44 := (Built.sim_ListGroup_Valid.localize h40.plus).call h43
    let h45 := h27.down h40
    let h46 := h44.call h45
    let h47 := h44.call h41
    let h48 := h34.down h40
    let h49 := Built.sim_ListGroup_join.localize h40.plus
    let h56 := h48.call h45
    let h58 := h48.call h41
    let h60 := (h48.call (((h49.call h43).call h45).call h41)).is (((h49.call (h32.down h40)).call h56).call h58)
    let h71 := h26.every (h40.every (h46.imp (h47.imp ((h56.is h58).imp (h45.is h41)))))
    let h72 := (h26.every (h40.every (h46.imp (h47.imp h60)))).and h71
    let h73 := (h26.every (((h28.call h29).call h27).imp ((h28.call h32).call (h34.call h27)))).and h72
    let h74 := ((h10.call ((h12.call (h13.call h15)).call h18)).is ((h12.call (h13.call h21)).call h18)).and h73
    exact Live.close (h2.lam (h5.lam (h9.any h74)))
  decide

theorem Built.sim_Abelian_Fits : Built (@TreeColors.Abelian.Fits) (10000000000000) := by
  apply Built.grow
  · refine Live.close (Live.congr (Built.sim_ListGroup_Fits.localize (fun _ : Unit => digit 0)) ?_)
    intro _;funext s t;exact propext (TreeColors.ListGroup.equivalent s t)
  decide

theorem Built.sim_Abelian_Small : Built (@TreeColors.Abelian.Small) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := (Area.nat.localize h1.plus).list
    let h5 := h4.here
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h16 := ((Built.less.localize h6.plus).call (Live.nat 0 h6.plus)).call h7
    let h27 := ((Built.power.localize h4.plus).call ((h1.here).down h4)).call (Live.nat 3 h4.plus)
    let h28 := ((Built.upto.localize h4.plus).call ((Built.sum.localize h4.plus).call h5)).call h27
    let h29 := (h6.every ((((Live.mem (Area.nat.localize h6.plus)).call (h5.down h6)).call h7).imp h16)).and h28
    exact Live.close (h1.lam (h4.lam h29))
  decide

theorem Built.sim_Abelian_run : Built (@TreeColors.Abelian.run) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h13 := ((Built.add.localize h3.plus).call ((h1.here).down h3)).call (h3.here)
    let h15 := h3.lam ((Built.sim_Abelian_Small.localize h3.plus).call h13)
    exact Live.close (h1.lam (((Live.sim_record (h3.list)).call (Built.sim_Abelian_Fits.localize h1.plus)).call h15))
  decide

theorem Built.sim_thirtySeventhEntry : Built (@TreeColors.thirtySeventhEntry) (10000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtySixthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Abelian_run.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory37 : 2^TreeColors.thirtySeventhEntry < capacitor :=
  affordable Built.sim_thirtySeventhEntry (q:=208) (by decide) (by decide)

end
end Kinetic
