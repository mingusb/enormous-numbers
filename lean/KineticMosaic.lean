import KineticCells

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Mosaic_rim : Built (@TreeColors.Mosaic.rim) (1000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Cells_Cell.localize (fun _ : Unit => digit 0)
    let h2 := Area.bool.localize (fun _ : Unit => digit 0)
    let h5 := Built.sim_Cells_Cell_blank.localize (fun _ : Unit => digit 0)
    let h10 := ((Live.paired h1 h2).call h5).call (Built.b0.localize (fun _ : Unit => digit 0))
    exact Live.close (((Live.paired h1 (h1.prod h2)).call h5).call h10)
  decide

theorem Live.sim_Mosaic_edges {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Mosaic.edges (A i)) (1000000000*u0 + 1000000000) := by
  apply Live.bump
  · let h1 := zA.list
    let h3 := zA.down h1
    let h8 := h3.down h3
    let h9 := Area.bool.localize h3.plus
    let h10 := h8.prod h9
    let h11 := Live.cons h10
    let h13 := (Live.paired h8 h9).call (h3.here)
    let h21 := (h11.call (h13.call (Built.b1.localize h3.plus))).call (Live.nil h10)
    let h23 := h3.lam ((h11.call (h13.call (Built.b0.localize h3.plus))).call h21)
    exact (h1.lam (((Live.flatMap h3 (h3.prod (Area.bool.localize h1.plus))).call h23).call (h1.here)))
  omega

theorem Built.sim_Mosaic_stock : Built (@TreeColors.Mosaic.stock) (100000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h3 := Area.sim_Cells_Cell.localize h1.plus
    let h4 := h3.prod h3
    let h5 := Area.bool.localize h1.plus
    let h6 := h4.prod h5
    let h7 := h6.prod h6
    let h8 := h3.prod h5
    let h9 := h3.prod h8
    let h15 := Area.sim_Cells_Cell.localize h7.plus
    let h17 := h15.prod (Area.bool.localize h7.plus)
    let h18 := h17.prod h17
    let h19 := h15.prod h17
    let h24 := Area.sim_Cells_Cell.localize h18.plus
    let h25 := Area.bool.localize h18.plus
    let h26 := h24.prod h25
    let h27 := h24.prod h26
    let h32 := Live.paired h24 h26
    let h33 := Live.fst h24 h24
    let h34 := h24.prod h24
    let h35 := Live.fst h34 h25
    let h36 := h34.prod h25
    let h38 := (h7.here).down h18
    let h39 := (Live.fst h36 h36).call h38
    let h40 := h35.call h39
    let h43 := Live.paired h24 h25
    let h44 := Live.snd h24 h24
    let h47 := Live.snd h34 h25
    let h50 := (h32.call (h33.call h40)).call ((h43.call (h44.call h40)).call (h47.call h39))
    let h53 := (Live.snd h36 h36).call h38
    let h54 := h35.call h53
    let h61 := (h32.call (h33.call h54)).call ((h43.call (h44.call h54)).call (h47.call h53))
    let h63 := (Live.paired (h27.prod h27) (h26.prod h26)).call (((Live.paired h27 h27).call h50).call h61)
    let h72 := (Live.sim_Mosaic_edges h15).call ((Built.sim_Cells_alphabet.localize h7.plus).call (h2.down h7))
    let h73 := (Live.sim_Duet_pairs h17).call h72
    let h75 := h7.lam (((Live.map h18 ((h19.prod h19).prod h18)).call (h18.lam (h63.call (h18.here)))).call h73)
    let h82 := (Live.sim_Duet_pairs h3).call ((Built.sim_Cells_alphabet.localize h1.plus).call h2)
    let h84 := (Live.sim_Duet_pairs h6).call ((Live.sim_Mosaic_edges h4).call h82)
    exact Live.close (h1.lam (((Live.flatMap h7 ((h9.prod h9).prod (h8.prod h8))).call h75).call h84))
  decide

theorem Built.sim_Mosaic_atSq : Built (@TreeColors.Mosaic.atSq) (1000000000000) := by
  apply Built.grow
  · let h3 := Area.sim_Cells_Cell.localize (fun _ : Unit => digit 0)
    let h6 := h3.prod (h3.prod (Area.bool.localize (fun _ : Unit => digit 0)))
    let h8 := (Area.int.localize (fun _ : Unit => digit 0)).arr ((Area.nat.localize (fun _ : Unit => digit 0)).arr h6)
    let h14 := (Area.sim_Cells_Cell.localize h8.plus).prod (Area.bool.localize h8.plus)
    let h16 := (Area.int.localize h8.plus).arr ((Area.nat.localize h8.plus).arr h14)
    let h18 := Area.int.localize h16.plus
    let h20 := Area.nat.localize h18.plus
    let h21 := h20.here
    let h22 := Area.sim_Cells_Cell.localize h20.plus
    let h24 := h22.prod (Area.bool.localize h20.plus)
    let h25 := h22.prod h24
    let h32 := (((h8.here).down h16).down h18).down h20
    let h33 := (h18.here).down h20
    let h40 := Live.nat 1 h20.plus
    let h42 := ((Built.int_add.localize h20.plus).call h33).call ((Built.sim_Int_ofNat.localize h20.plus).call h40)
    let h45 := ((Live.paired h25 h25).call ((h32.call h33).call h21)).call ((h32.call h42).call h21)
    let h50 := (((h16.here).down h18).down h20).call h33
    let h56 := h50.call (((Built.add.localize h20.plus).call h21).call h40)
    let h57 := ((Live.paired h24 h24).call (h50.call h21)).call h56
    let h62 := h8.lam (h16.lam (h18.lam (h20.lam (((Live.paired (h25.prod h25) (h24.prod h24)).call h45).call h57))))
    exact Live.close h62
  decide

theorem Built.sim_Mosaic_Fits : Built (@TreeColors.Mosaic.Fits) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Cells_Cell.localize h1.plus
    let h5 := h3.prod (Area.bool.localize h1.plus)
    let h6 := h3.prod h5
    let h10 := ((h6.prod h6).prod (h5.prod h5)).list
    let h14 := (Area.int.localize h10.plus).arr (Area.sim_Cells_Cell.localize h10.plus)
    let h16 := Area.nat.localize h14.plus
    let h18 := Area.nat.localize h16.plus
    let h20 := Area.int.localize h18.plus
    let h24 := Area.sim_Cells_Cell.localize h20.plus
    let h28 := (Area.nat.localize h20.plus).arr (h24.prod (h24.prod (Area.bool.localize h20.plus)))
    let h29 := (Area.int.localize h20.plus).arr h28
    let h35 := (Area.sim_Cells_Cell.localize h29.plus).prod (Area.bool.localize h29.plus)
    let h37 := (Area.int.localize h29.plus).arr ((Area.nat.localize h29.plus).arr h35)
    let h39 := Area.prop.localize h37.plus
    let h40 := h39.here
    let h47 := ((((h18.here).down h20).down h29).down h37).down h39
    let h52 := (((h20.here).down h29).down h37).down h39
    let h55 := Built.sim_Int_ofNat.localize h39.plus
    let h58 := (Built.int_neg.localize h39.plus).call (h55.call (Live.nat 1 h39.plus))
    let h68 := ((((((((h1.here).down h10).down h14).down h16).down h18).down h20).down h29).down h37).down h39
    let h77 := (((((h16.here).down h18).down h20).down h29).down h37).down h39
    let h79 := ((Built.int_add.localize h39.plus).call h52).call (h55.call h77)
    let h81 := Area.nat.localize h39.plus
    let h82 := h81.here
    let h88 := ((h29.here).down h37).down h39
    let h89 := h88.down h81
    let h90 := h52.down h81
    let h93 := Built.sim_Mosaic_rim.localize h81.plus
    let h99 := (Built.sim_Int_ofNat.localize h81.plus).call (h77.down h81)
    let h103 := ((h89.call (((Built.int_add.localize h81.plus).call h90).call h99)).call h82).is h93
    let h104 := (((h89.call h90).call h82).is h93).and h103
    let h107 := Area.int.localize h39.plus
    let h108 := h107.here
    let h110 := h52.down h107
    let h112 := ((Built.int_upto.localize h107.plus).call h110).call h108
    let h118 := h77.down h107
    let h119 := (Built.sim_Int_ofNat.localize h107.plus).call h118
    let h120 := ((Built.int_add.localize h107.plus).call h110).call h119
    let h121 := ((Built.int_less.localize h107.plus).call h108).call h120
    let h123 := ((h37.here).down h39).down h107
    let h124 := h123.call h108
    let h127 := Area.sim_Cells_Cell.localize h107.plus
    let h128 := Area.bool.localize h107.plus
    let h137 := ((((((((h14.here).down h16).down h18).down h20).down h29).down h37).down h39).down h107).call h108
    let h140 := ((Live.paired h127 h128).call h137).call (Built.b1.localize h107.plus)
    let h146 := h47.down h107
    let h150 := ((Live.fst h127 h128).call (h124.call h146)).is (Built.sim_Cells_Cell_blank.localize h107.plus)
    let h154 := Area.nat.localize h107.plus
    let h155 := h154.here
    let h157 := h110.down h154
    let h159 := h108.down h154
    let h167 := (Built.sim_Int_ofNat.localize h154.plus).call (h118.down h154)
    let h168 := ((Built.int_add.localize h154.plus).call h157).call h167
    let h174 := Area.sim_Cells_Cell.localize h154.plus
    let h176 := h174.prod (Area.bool.localize h154.plus)
    let h177 := h174.prod h176
    let h189 := ((((((((h10.here).down h14).down h16).down h18).down h20).down h29).down h37).down h39).down h107
    let h197 := ((Built.sim_Mosaic_atSq.localize h154.plus).call ((h88.down h107).down h154)).call (h123.down h154)
    let h199 := (h197.call h159).call h155
    let h200 := ((Live.mem ((h177.prod h177).prod (h176.prod h176))).call (h189.down h154)).call h199
    let h201 := (((Built.less.localize h154.plus).call h155).call (h146.down h154)).imp h200
    let h202 := (((Built.int_less.localize h154.plus).call h159).call h168).imp h201
    let h205 := h107.every (h154.every ((((Built.int_upto.localize h154.plus).call h157).call h159).imp h202))
    let h207 := (h107.every (h112.imp (h121.imp h150))).imp (h205.imp h40)
    let h208 := (h107.every (h112.imp (h121.imp ((h124.call (Live.nat 0 h107.plus)).is h140)))).imp h207
    let h209 := (h81.every ((((Built.less.localize h81.plus).call h82).call (h47.down h81)).imp h104)).imp h208
    let h210 := (((Built.int_less.localize h39.plus).call (h55.call h68)).call h79).imp h209
    let h211 := (((Built.int_upto.localize h39.plus).call h52).call h58).imp h210
    let h214 := h39.every (((((Built.less.localize h39.plus).call (Live.nat 0 h39.plus)).call h47).imp h211).imp h40)
    refine Live.close (Live.congr (h1.lam (h10.lam (h14.lam (h16.lam (h18.lam (h20.lam (h29.lam (h37.lam h214)))))))) ?_)
    intro _
    funext b0 b1 b2 b3 b4 b5 b6 b7
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Mosaic.Fits b0 b1 b2 b3 b4 b5 b6 b7) (@TreeColors.Mosaic.Fits.mk b0 b1 b2 b3 b4 b5
        b6 b7)
    intro m r h0
    induction m with
    | @mk x0 x1 x2 x3 x4 x5 x6 => exact h0 x0 x1 x2 x3 x4 x5 x6
  decide

theorem Built.sim_Mosaic_Possible : Built (@TreeColors.Mosaic.Possible) (1000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Cells_Cell.localize h1.plus
    let h5 := h3.prod (Area.bool.localize h1.plus)
    let h6 := h3.prod h5
    let h10 := ((h6.prod h6).prod (h5.prod h5)).list
    let h14 := (Area.int.localize h10.plus).arr (Area.sim_Cells_Cell.localize h10.plus)
    let h16 := Area.nat.localize h14.plus
    let h18 := Area.nat.localize h16.plus
    let h20 := Area.int.localize h18.plus
    let h24 := Area.sim_Cells_Cell.localize h20.plus
    let h28 := (Area.nat.localize h20.plus).arr (h24.prod (h24.prod (Area.bool.localize h20.plus)))
    let h29 := (Area.int.localize h20.plus).arr h28
    let h35 := (Area.sim_Cells_Cell.localize h29.plus).prod (Area.bool.localize h29.plus)
    let h37 := (Area.int.localize h29.plus).arr ((Area.nat.localize h29.plus).arr h35)
    let h46 := (((((((h1.here).down h10).down h14).down h16).down h18).down h20).down h29).down h37
    let h53 := ((((((h10.here).down h14).down h16).down h18).down h20).down h29).down h37
    let h59 := (((((h14.here).down h16).down h18).down h20).down h29).down h37
    let h64 := ((((h16.here).down h18).down h20).down h29).down h37
    let h68 := (((h18.here).down h20).down h29).down h37
    let h69 := (((((Built.sim_Mosaic_Fits.localize h37.plus).call h46).call h53).call h59).call h64).call h68
    let h76 := h37.any (((h69.call (((h20.here).down h29).down h37)).call ((h29.here).down h37)).call (h37.here))
    exact Live.close (h1.lam (h10.lam (h14.lam (h16.lam (h18.any (h20.any (h29.any h76)))))))
  decide

theorem Built.sim_Mosaic_First : Built (@TreeColors.Mosaic.First) (10000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Cells_Cell.localize h1.plus
    let h5 := h3.prod (Area.bool.localize h1.plus)
    let h6 := h3.prod h5
    let h10 := ((h6.prod h6).prod (h5.prod h5)).list
    let h14 := (Area.int.localize h10.plus).arr (Area.sim_Cells_Cell.localize h10.plus)
    let h16 := Area.nat.localize h14.plus
    let h17 := h16.here
    let h18 := Area.sim_Cells_Cell.localize h16.plus
    let h20 := h18.prod (Area.bool.localize h16.plus)
    let h21 := h18.prod h20
    let h24 := (h21.prod h21).prod (h20.prod h20)
    let h31 := (((h1.here).down h10).down h14).down h16
    let h32 := (Built.sim_Mosaic_stock.localize h16.plus).call h31
    let h37 := (Live.mem (h24.list)).call (((Live.sim_words h24).call h32).call ((Live.length h24).call h32))
    let h39 := ((h10.here).down h14).down h16
    let h44 := (Built.sim_Cells_sites.localize h16.plus).call h31
    let h47 := (Built.sim_Cells_alphabet.localize h16.plus).call h31
    let h49 := (h14.here).down h16
    let h56 := Area.nat.localize h16.plus
    let h57 := h56.here
    let h63 := h49.down h56
    let h64 := (((Built.sim_Mosaic_Possible.localize h56.plus).call (h31.down h56)).call (h39.down h56)).call h63
    let h71 := h56.every ((h64.call h57).imp (((Built.upto.localize h56.plus).call (h17.down h56)).call h57))
    let h72 := (((((Built.sim_Mosaic_Possible.localize h16.plus).call h31).call h39).call h49).call h17).and h71
    let h73 := ((((Live.sim_Cells_Limited (Area.int.localize h16.plus)).call h44).call h47).call h49).and h72
    exact Live.close (h1.lam (h10.lam (h14.lam (h16.lam ((h37.call h39).and h73)))))
  decide

theorem Built.sim_Mosaic_width : Built (@TreeColors.Mosaic.width) (100000000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.sim_Cells_Cell.localize h4.plus
    let h8 := h6.prod (Area.bool.localize h4.plus)
    let h9 := h6.prod h8
    let h13 := ((h9.prod h9).prod (h8.prod h8)).list
    let h17 := (Area.int.localize h13.plus).arr (Area.sim_Cells_Cell.localize h13.plus)
    let h24 := (h13.here).down h17
    let h25 := ((Built.sim_Mosaic_First.localize h17.plus).call ((((h1.here).down h4).down h13).down h17)).call h24
    let h32 := h4.lam (h13.any (h17.any ((h25.call (h17.here)).call (((h4.here).down h13).down h17))))
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call h32))
  decide

theorem Built.sim_thirtyFirstEntry : Built (@TreeColors.thirtyFirstEntry) (10000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_thirtiethEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Mosaic_width.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory31 : 2^TreeColors.thirtyFirstEntry < capacitor :=
  affordable Built.sim_thirtyFirstEntry (q:=184) (by decide) (by decide)

end
end Kinetic
