import KineticRadix

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field


open TreeColors.Radix

theorem tinyBase {b : Nat} (u : b < 2) {t : Term} (h : Normal b t) : t = .zero := by
  cases t with
  | zero => rfl
  | node e t =>
    have v := h.2.2
    cases b with
    | zero => rw [Nat.pow_succ,Nat.mul_zero] at v;omega
    | succ b =>
      obtain rfl : b = 0 := by omega
      simp only [val] at v
      omega

theorem smallNote {b : Nat} (u : b < 2) (x : Nat) : notationAt b x = .zero := by
  unfold notationAt
  split
  next t => exact tinyBase u (Classical.choose_spec t).1
  next => rfl

theorem Built.sim_Radix_notationAt : Built (@TreeColors.Radix.notationAt) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr (h1.arr (Area.sim_Radix_Term.localize (fun _ : Unit => digit 0)))
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h11 := (h6.here).down h8
    let h13 := Live.nat 2 h8.plus
    let h18 := ((((h4.here).down h6).down h8).call h11).call h9
    let h20 := h18.is (Built.sim_Radix_Term_zero.localize h8.plus)
    let h31 := (((Built.sim_Radix_val.localize h8.plus).call h11).call h18).is h9
    let h32 := (((Built.sim_Radix_Normal.localize h8.plus).call h11).call h18).and h31
    let h33 := (((Built.upto.localize h8.plus).call h13).call h11).imp h32
    refine Live.close (Live.solve (h4.lam (h6.every (h8.every (((((Built.less.localize h8.plus).call h11).call h13).imp h20).and h33)))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext b x
      by_cases s : b < 2
      · exact (smallNote s x).trans ((h b x).1 s).symm
      have t : 2 ≤ b := by omega
      have a := (h b x).2 t
      have z := note t x
      exact TreeColors.Radix.unique t z.1 a.1 (z.2.trans a.2.symm)
    rintro rfl b x
    exact ⟨fun w => smallNote w x,fun w => note w x⟩
  decide

theorem Built.sim_Radix_change : Built (@TreeColors.Radix.change) (10000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h14 := ((Built.sim_Radix_notationAt.localize h5.plus).call (((h1.here).down h3).down h5)).call (h5.here)
    exact Live.close (h1.lam (h3.lam (h5.lam (((Built.sim_Radix_val.localize h5.plus).call ((h3.here).down h5)).call h14))))
  decide

theorem Built.sim_Radix_seq : Built (@TreeColors.Radix.seq) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h1.arr (h1.arr (h1.arr h1))
    let h6 := Area.nat.localize h4.plus
    let h8 := Area.nat.localize h6.plus
    let h9 := h8.here
    let h11 := ((h4.here).down h6).down h8
    let h12 := (h6.here).down h8
    let h20 := Area.nat.localize h8.plus
    let h21 := h20.here
    let h23 := h12.down h20
    let h26 := ((h11.down h20).call h23).call (h9.down h20)
    let h31 := Built.add.localize h20.plus
    let h33 := (h31.call h23).call h21
    let h36 := Live.nat 1 h20.plus
    let h39 := h26.call h21
    let h40 := (((Built.sim_Radix_change.localize h20.plus).call h33).call ((h31.call h33).call h36)).call h39
    let h45 := h8.every (h20.every ((h26.call (h21.succ)).is (((Built.sub.localize h20.plus).call h40).call h36)))
    let h47 := (h6.every (h8.every ((((h11.call h12).call h9).call (Live.nat 0 h8.plus)).is h9))).and (h6.every h45)
    refine Live.close (Live.solve (h4.lam h47) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨t0,t1⟩
      funext a0 a1 m
      induction m with
      | zero => rw [TreeColors.Radix.seq.eq_1,t0]
      | succ m ih => rw [TreeColors.Radix.seq.eq_2,t1,ih];rfl
    rintro rfl
    exact ⟨@TreeColors.Radix.seq.eq_1,@TreeColors.Radix.seq.eq_2⟩
  decide

theorem Built.sim_Radix_duration : Built (@TreeColors.Radix.duration) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := Area.nat.localize h3.plus
    let h13 := ((Built.sim_Radix_seq.localize h6.plus).call (((h1.here).down h3).down h6)).call ((h3.here).down h6)
    let h19 := h3.lam ((Built.mini.localize h3.plus).call (h6.lam ((h13.call (h6.here)).is (Live.nat 0 h6.plus))))
    exact Live.close (h1.lam h19)
  decide

theorem Built.sim_Radix_run : Built (@TreeColors.Radix.run) (10000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.here
    let h6 := (Built.power.localize h1.plus).call h2
    exact Live.close (h1.lam (((Built.sim_Radix_duration.localize h1.plus).call h2).call (h6.call (h6.call h2))))
  decide

end
end Kinetic
