import KineticRevision

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


namespace Paint_Register_Row

def encode : TreeColors.Register.Row → Signal
  | .mk x0 x1 x2 x3 => pair (digit 0) (pair (send x0) (pair (send x1) (pair (send x2) (pair (send x3) (digit 0)))))

theorem unstamp {lft rgt : TreeColors.Register.Row} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | mk x0 x1 x2 x3 =>
    cases rgt with
    | mk x0b x1b x2b x3b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h3 : x3 = x3b := Code.exact (pairEq.mp q).1
      rw [h0, h1, h2, h3]

instance : Code TreeColors.Register.Row := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0 x1 x2 x3, has (field Nat) x0 → has (field Nat) x1 → has (field Nat) x2 → has (field Nat) x3 → has w (pair (digit 0) (pair x0 (pair x1 (pair x2 (pair x3 (digit 0)))))))

theorem correct : stable (field TreeColors.Register.Row) := by
  intro x0 x1 x2 x3 h0 h1 h2 h3
  obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
  obtain ⟨x1b,rfl⟩ := getField (α:=Nat) h1
  obtain ⟨x2b,rfl⟩ := getField (α:=Nat) h2
  obtain ⟨x3b,rfl⟩ := getField (α:=Nat) h3
  exact sent (TreeColors.Register.Row.mk x0b x1b x2b x3b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Register.Row, has w (send val) := by
  rintro w p0 val
  induction val with
  | mk x0 x1 x2 x3 => exact p0 _ _ _ _ (sent x0) (sent x1) (sent x2) (sent x3)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h12 := (((Trace.input (fun s : Signal => s)).relay).relay).relay
    let h13 := ((Trace.input (extend (fun s : Signal => s))).relay).relay
    let h14 := (Trace.input (extend (extend (fun s : Signal => s)))).relay
    let h15 := Trace.input (extend (extend (extend (fun s : Signal => s))))
    let h19 := h13.pair (h14.pair (h15.pair (Trace.zero (extend (extend (extend (extend (fun s : Signal => s))))))))
    let h21 := (Trace.digit 0 (extend (extend (extend (extend (fun s : Signal => s)))))).pair (h12.pair h19)
    let h23 := (Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h15
    let h24 := h23.ifThen ((((((Trace.source (fun s : Signal => s)).relay).relay).relay).relay).inside h21)
    let h26 := ((Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h14).ifThen h24
    let h28 := ((Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h13).ifThen h26
    let h30 := ((Area.nat.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h12).ifThen h28
    exact ((((h30.forallWire).forallWire).forallWire).forallWire)
  decide

end Paint_Register_Row

theorem Area.sim_Register_Row : Area TreeColors.Register.Row 20000 :=
  Area.closure Paint_Register_Row.correct Paint_Register_Row.covered Paint_Register_Row.check

theorem Built.sim_Register_Row_mk : Built TreeColors.Register.Row.mk 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    apply Routed.abs Area.nat
    exact (Trace.digit 0 _).pair (((((Routed.var _ Nat).wk Nat).wk Nat).wk Nat).trace.pair ((((Routed.var _ Nat).wk Nat).wk Nat).trace.pair (((Routed.var _ Nat).wk Nat).trace.pair ((Routed.var _ Nat).trace.pair (Trace.zero _)))))
  decide

theorem Built.sim_Register_atSlot : Built (@TreeColors.Register.atSlot) (10000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h11 := Built.add.localize h5.plus
    let h16 := Live.nat 1 h5.plus
    let h19 := h11.call (((Built.mul.localize h5.plus).call ((h3.here).down h5)).call ((h11.call (h5.here)).call h16))
    let h23 := h3.lam (h5.lam (((Built.mod.localize h5.plus).call (((h1.here).down h3).down h5)).call (h19.call h16)))
    exact Live.close (h1.lam h23)
  decide

theorem Built.sim_Register_decode : Built (@TreeColors.Register.decode) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h12 := (h3.here).down h5
    let h13 := ((Built.sim_Register_atSlot.localize h5.plus).call (((h1.here).down h3).down h5)).call h12
    let h17 := ((Built.mul.localize h5.plus).call (Live.nat 4 h5.plus)).call (h5.here)
    let h21 := (Built.add.localize h5.plus).call h17
    let h24 := h13.call (h21.call (Live.nat 1 h5.plus))
    let h28 := h13.call (h21.call (Live.nat 2 h5.plus))
    let h32 := h13.call (h21.call (Live.nat 3 h5.plus))
    let h33 := ((((Built.sim_Register_Row_mk.localize h5.plus).call (h13.call h17)).call h24).call h28).call h32
    exact Live.close (h1.lam (h3.lam (h5.lam h33)))
  decide

theorem Built.sim_Register_legal : Built (@TreeColors.Register.legal) (1000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := Area.sim_Register_Row.localize (fun _ : Unit => digit 0)
    let h7 := (h1.arr h2).arr (h1.arr (h2.arr (Area.prop.localize (fun _ : Unit => digit 0))))
    let h11 := (Area.nat.localize h7.plus).arr (Area.sim_Register_Row.localize h7.plus)
    let h13 := Area.nat.localize h11.plus
    let h15 := Area.nat.localize h13.plus
    let h17 := Area.nat.localize h15.plus
    let h19 := Area.nat.localize h17.plus
    let h20 := h19.here
    let h25 := (((((h7.here).down h11).down h13).down h15).down h17).down h19
    let h29 := ((((h11.here).down h13).down h15).down h17).down h19
    let h33 := (((h13.here).down h15).down h17).down h19
    let h34 := (h25.call h29).call h33
    let h35 := Built.sim_Register_Row_mk.localize h19.plus
    let h37 := ((h15.here).down h17).down h19
    let h39 := (h17.here).down h19
    let h41 := Live.nat 0 h19.plus
    let h47 := ((Built.upto.localize h19.plus).call h39).call h20
    let h51 := h15.every (h17.every (h19.every ((h34.call ((((h35.call h37).call h39).call h41).call h20)).is h47)))
    let h60 := Area.nat.localize h19.plus
    let h61 := h60.here
    let h64 := h33.down h60
    let h66 := Area.nat.localize h60.plus
    let h67 := h66.here
    let h68 := h29.down h60
    let h69 := h68.down h66
    let h70 := h61.down h66
    let h75 := h37.down h60
    let h76 := h75.down h66
    let h78 := h39.down h60
    let h79 := h78.down h66
    let h80 := (((Built.sim_Register_Row_mk.localize h66.plus).call (Live.nat 0 h66.plus)).call h76).call h79
    let h88 := h20.down h60
    let h89 := h88.down h66
    let h90 := ((Built.upto.localize h66.plus).call (((Built.add.localize h66.plus).call h67).call h67)).call h89
    let h92 := h66.any (((h69.call h70).is (h80.call h67)).and h90)
    let h94 := h60.any ((((Built.less.localize h60.plus).call h61).call h64).and h92)
    let h97 := h17.every (h19.every ((h34.call ((((h35.call h41).call h37).call (h39.succ)).call h20)).is h94))
    let h110 := ((((Built.sim_Register_Row_mk.localize h60.plus).call (h75.succ)).call h78).call (h88.succ)).call h61
    let h114 := h64.down h66
    let h116 := Area.nat.localize h66.plus
    let h117 := h116.here
    let h122 := Area.nat.localize h116.plus
    let h124 := Area.nat.localize h122.plus
    let h125 := h124.here
    let h128 := ((h69.down h116).down h122).down h124
    let h133 := Built.sim_Register_Row_mk.localize h124.plus
    let h134 := Built.add.localize h124.plus
    let h137 := ((h76.down h116).down h122).down h124
    let h139 := Live.nat 1 h124.plus
    let h148 := ((h89.down h116).down h122).down h124
    let h149 := ((h133.call ((h134.call h137).call h139)).call (((h79.down h116).down h122).down h124)).call h148
    let h150 := (h122.here).down h124
    let h161 := (((h133.call h137).call h150).call ((h134.call h150).call h139)).call h125
    let h168 := ((Built.upto.localize h124.plus).call h125).call (((h70.down h116).down h122).down h124)
    let h169 := ((h128.call ((h117.down h122).down h124)).is h161).and h168
    let h171 := h124.any (((h128.call (((h67.down h116).down h122).down h124)).is (h149.call h150)).and h169)
    let h174 := h116.any ((((Built.less.localize h116.plus).call h117).call (h114.down h116)).and (h122.any h171))
    let h176 := h66.any ((((Built.less.localize h66.plus).call h67).call h114).and h174)
    let h180 := h17.every (h19.every (h60.every (((((h25.down h60).call h68).call h64).call h110).is h176)))
    let h184 := (h11.every (h13.every (h15.every h97))).and (h11.every (h13.every (h15.every h180)))
    refine Live.close (Live.solve (h7.lam ((h11.every (h13.every h51)).and h184)) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨a,b,c⟩
      funext T i q
      rcases q with ⟨d,s,(_|k),u⟩
      · exact (a T i d s u).symm
      cases d with
      | zero => exact (b T i s k u).symm
      | succ d => exact (c T i d s k u).symm
    rintro rfl
    exact ⟨@TreeColors.Register.legal.eq_1,@TreeColors.Register.legal.eq_2,@TreeColors.Register.legal.eq_3⟩
  decide

theorem Built.sim_Register_sound : Built (@TreeColors.Register.sound) (10000000000000) := by
  apply Built.grow
  · let h2 := Area.sim_Register_Row.localize (fun _ : Unit => digit 0)
    let h3 := (Area.nat.localize (fun _ : Unit => digit 0)).arr h2
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h15 := ((h3.here).down h5).down h7
    let h19 := (((Built.sim_Register_legal.localize h7.plus).call h15).call h8).call (h15.call h8)
    let h23 := h3.lam (h5.lam (h7.every ((((Built.less.localize h7.plus).call h8).call ((h5.here).down h7)).imp h19)))
    exact Live.close h23
  decide

theorem Built.sim_Register_certifies : Built (@TreeColors.Register.certifies) (100000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h6 := h5.here
    let h9 := (h3.here).down h5
    let h11 := Area.nat.localize h5.plus
    let h12 := h11.here
    let h15 := h9.down h11
    let h20 := h6.down h11
    let h21 := ((Built.sim_Register_decode.localize h11.plus).call h15).call h20
    let h26 := ((Built.add.localize h11.plus).call h12).call (Live.nat 1 h11.plus)
    let h28 := Area.nat.localize h11.plus
    let h35 := h12.down h28
    let h36 := (((Built.sim_Register_decode.localize h28.plus).call (h15.down h28)).call (h20.down h28)).call h35
    let h41 := ((((h1.here).down h3).down h5).down h11).down h28
    let h45 := (((Built.sim_Register_Row_mk.localize h28.plus).call h41).call h41).call (Live.nat 1 h28.plus)
    let h48 := h28.any (h36.is (h45.call (h28.here)))
    let h49 := (((Built.sim_Register_sound.localize h11.plus).call h21).call h26).and h48
    let h51 := h11.any ((((Built.upto.localize h11.plus).call h12).call h15).and h49)
    exact Live.close (h1.lam (h3.lam (h5.any ((((Built.upto.localize h5.plus).call h6).call h9).and h51))))
  decide

theorem Built.sim_Register_bits : Built (@TreeColors.Register.bits) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := Area.nat.localize h1.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h14 := ((Built.power.localize h6.plus).call (Live.nat 2 h6.plus)).call ((h4.here).down h6)
    let h20 := ((Built.sim_Register_certifies.localize h6.plus).call (((h1.here).down h4).down h6)).call h7
    let h23 := h4.lam (h6.any ((((Built.less.localize h6.plus).call h7).call h14).and h20))
    exact Live.close (h1.lam ((Built.mini.localize h1.plus).call h23))
  decide

theorem Built.sim_Channels_batch : Built (@TreeColors.Channels.batch) (1000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := (Area.nat.localize h3.plus).list
    let h7 := h6.here
    let h8 := Area.nat.localize h6.plus
    let h17 := h8.here
    let h28 := ((Built.less.localize h8.plus).call h17).call ((((h1.here).down h3).down h6).down h8)
    let h30 := h8.every ((((Live.mem (Area.nat.localize h8.plus)).call (h7.down h8)).call h17).imp h28)
    let h31 := (((Built.upto.localize h6.plus).call ((h3.here).down h6)).call ((Live.length h8).call h7)).and h30
    exact Live.close (h1.lam (h3.lam (h6.lam (((Live.nodup h8).call h7).and h31))))
  decide

theorem Built.sim_Channels_apart : Built (@TreeColors.Channels.apart) (10000000000000000) := by
  apply Built.grow
  · let h2 := (Area.nat.localize (fun _ : Unit => digit 0)).list
    let h5 := (Area.nat.localize h2.plus).list
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h10 := Live.mem (Area.nat.localize h7.plus)
    let h19 := ((h10.call (((h2.here).down h5).down h7)).call h8).imp (((h10.call ((h5.here).down h7)).call h8).neg)
    exact Live.close (h2.lam (h5.lam (h7.every h19)))
  decide

theorem Built.sim_Channels_assigns : Built (@TreeColors.Channels.assigns) (100000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := (h7.list).arr h7
    let h12 := (Area.nat.localize h9.plus).list
    let h13 := h12.here
    let h18 := ((((h1.here).down h3).down h5).down h9).down h12
    let h22 := (((h3.here).down h5).down h9).down h12
    let h26 := (h9.here).down h12
    let h31 := ((Built.less.localize h12.plus).call (h26.call h13)).call (((h5.here).down h9).down h12)
    let h33 := h12.every (((((Built.sim_Channels_batch.localize h12.plus).call h18).call h22).call h13).imp h31)
    let h35 := (Area.nat.localize h12.plus).list
    let h36 := h35.here
    let h41 := ((Built.sim_Channels_batch.localize h35.plus).call (h18.down h35)).call (h22.down h35)
    let h42 := h13.down h35
    let h48 := h26.down h35
    let h52 := ((h48.call h42).is (h48.call h36)).neg
    let h54 := (h41.call h36).imp ((((Built.sim_Channels_apart.localize h35.plus).call h42).call h36).imp h52)
    exact Live.close (h1.lam (h3.lam (h5.lam (h9.lam (h33.and (h12.every (h35.every ((h41.call h42).imp h54))))))))
  decide

theorem Built.sim_Channels_count : Built (@TreeColors.Channels.count) (1000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h6 := Area.nat.localize h3.plus
    let h8 := Area.nat.localize h6.plus
    let h10 := (h8.list).arr h8
    let h18 := ((h3.here).down h6).down h10
    let h19 := ((Built.sim_Channels_assigns.localize h10.plus).call ((((h1.here).down h3).down h6).down h10)).call h18
    let h25 := (Built.mini.localize h3.plus).call (h6.lam (h10.any ((h19.call ((h6.here).down h10)).call (h10.here))))
    exact Live.close (h1.lam (h3.lam h25))
  decide

theorem Built.sim_Channels_price : Built (@TreeColors.Channels.price) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h5 := (Built.sim_Suite_horizon.localize h1.plus).call (h1.here)
    let h10 := ((Built.div.localize h1.plus).call h5).call (Live.nat 3 h1.plus)
    exact Live.close (h1.lam (((Built.sim_Channels_count.localize h1.plus).call h5).call h10))
  decide

theorem Built.sim_fiftySixthEntry : Built (@TreeColors.fiftySixthEntry) (100000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftyFifthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Register_bits.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem Built.sim_fiftySeventhEntry : Built (@TreeColors.fiftySeventhEntry) (1000000000000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fiftySixthEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Channels_price.localize (fun _ : Unit => digit 0)).call h2)
  decide

set_option exponentiation.threshold 576 in
theorem victory57 : 2^TreeColors.fiftySeventhEntry < capacitor :=
  affordable Built.sim_fiftySeventhEntry (q:=288) (by decide) (by decide)

end
end Kinetic
