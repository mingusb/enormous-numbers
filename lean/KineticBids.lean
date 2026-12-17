import KineticRegister

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Bid_Win : Built (@TreeColors.Bid.Win) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (h1.arr (h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))))
    let h8 := Area.nat.localize h6.plus
    let h12 := (Area.nat.localize h8.plus).arr (Area.prop.localize h8.plus)
    let h13 := h12.here
    let h14 := Area.nat.localize h12.plus
    let h16 := Area.nat.localize h14.plus
    let h18 := Area.nat.localize h16.plus
    let h20 := Area.nat.localize h18.plus
    let h21 := h20.here
    let h28 := (h14.here).down h16
    let h30 := (h28.down h18).down h20
    let h33 := ((h16.here).down h18).down h20
    let h34 := ((((((((h6.here).down h8).down h12).down h14).down h16).down h18).down h20).call h30).call h33
    let h36 := h34.call ((h18.here).down h20)
    let h46 := (h13.down h14).down h16
    let h49 := ((h46.down h18).down h20).call h21
    let h51 := h20.every ((h36.call (((Built.add.localize h20.plus).call h21).call (Live.nat 1 h20.plus))).imp h49)
    let h57 := h14.every (h16.every ((h18.every (h20.any (h36.call h21))).imp ((h18.every h51).imp (h46.call h28))))
    refine Live.close (Live.congr (h6.lam (h8.lam (h12.every (h57.imp (h13.call ((h8.here).down h12)))))) ?_)
    intro _
    funext b0 b1
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Bid.Win b0) (@TreeColors.Bid.Win.move b0)
    intro m r h0
    induction m with
    | @move x0 x1 x2 _x3 ih => exact h0 x0 x1 x2 ih
  decide

theorem Built.sim_Bid_opening : Built (@TreeColors.Bid.opening) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := h1.arr (h1.arr (h1.arr (h1.arr (Area.prop.localize (fun _ : Unit => digit 0)))))
    let h8 := Area.nat.localize h6.plus
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h14 := Area.nat.localize h12.plus
    let h15 := h14.here
    let h19 := ((((h6.here).down h8).down h10).down h12).down h14
    let h27 := (h12.here).down h14
    let h28 := ((h19.call ((((h8.here).down h10).down h12).down h14)).call (((h10.here).down h12).down h14)).call h27
    let h39 := ((Built.sim_Bid_Win.localize h14.plus).call h19).call h15
    let h41 := h14.every ((h28.call (((Built.add.localize h14.plus).call h15).call (Live.nat 1 h14.plus))).imp h39)
    exact Live.close (h6.lam (h8.lam (h10.lam ((h12.every (h14.any (h28.call h15))).and (h12.every h41)))))
  decide

theorem Built.sim_Bid_rules : Built (@TreeColors.Bid.rules) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Scan_Box.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h6 := (Built.sim_Machine_Eval.localize h1.plus).call ((Built.sim_Scan_Box_q.localize h1.plus).call h2)
    exact Live.close (h1.lam (h6.call ((Built.sim_Scan_Box_d.localize h1.plus).call h2)))
  decide

theorem Built.sim_Bid_score : Built (@TreeColors.Bid.score) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h9 := ((h1.here).down h3).down h5
    let h11 := (h3.here).down h5
    let h13 := Area.nat.localize h5.plus
    let h14 := h13.here
    let h17 := h11.down h13
    let h19 := (Built.sim_Machine_Eval.localize h13.plus).call ((Built.sim_Scan_Box_p.localize h13.plus).call h17)
    let h25 := Live.nat 0 h13.plus
    let h27 := (((h19.call ((Built.sim_Scan_Box_e.localize h13.plus).call h17)).call (h9.down h13)).call h25).call h25
    let h32 := (Built.sim_Bid_opening.localize h13.plus).call ((Built.sim_Bid_rules.localize h13.plus).call h17)
    let h38 := (h5.here).down h13
    let h40 := Area.nat.localize h13.plus
    let h41 := h40.here
    let h45 := (Built.sim_Bid_rules.localize h40.plus).call (h17.down h40)
    let h51 := ((Built.mul.localize h40.plus).call (Live.nat 2 h40.plus)).call (h14.down h40)
    let h57 := ((Built.upto.localize h40.plus).call (h38.down h40)).call h41
    let h59 := h40.every (((((Built.sim_Bid_opening.localize h40.plus).call h45).call h51).call h41).imp h57)
    let h60 := ((h32.call (((Built.mul.localize h13.plus).call (Live.nat 2 h13.plus)).call h14)).call h38).and h59
    let h63 := (((Built.sim_Scan_Size.localize h5.plus).call h9).call h11).and (h13.any ((h27.call h14).and h60))
    exact Live.close (h1.lam (h3.lam (h5.lam h63)))
  decide

theorem Built.sim_Bid_stake : Built (@TreeColors.Bid.stake) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.sim_Scan_Box.localize h4.plus
    let h13 := (h4.here).down h6
    let h14 := (((Built.sim_Bid_score.localize h6.plus).call (((h1.here).down h4).down h6)).call (h6.here)).call h13
    exact Live.close (h1.lam ((Built.peak.localize h1.plus).call (h4.lam (h6.any h14))))
  decide

theorem Built.sim_fiftyEighthEntry : Built (@TreeColors.fiftyEighthEntry) (10000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftySeventhEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Bid_stake.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 584 in
theorem victory58 : 2^TreeColors.fiftyEighthEntry < capacitor :=
  affordable Built.sim_fiftyEighthEntry (q:=292) (by decide) (by decide)

end
end Kinetic
