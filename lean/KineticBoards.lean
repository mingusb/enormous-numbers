import KineticSand

namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


theorem Live.sim_Partite_Valid {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Partite.Valid (A i)) (1000000*u0 + 1000000) := by
  apply Live.bump
  · let h1 := Area.nat.localize e
    let h3 := Area.nat.localize h1.plus
    let h4 := zA.down h1
    let h8 := h3.arr (h3.arr (h4.arr (h4.arr h3)))
    let h10 := Area.nat.localize h8.plus
    let h12 := Area.nat.localize h10.plus
    let h16 := ((h4.down h8).down h10).down h12
    let h18 := h16.down h16
    let h28 := (((((h8.here).down h10).down h12).down h16).down h18).call ((((h10.here).down h12).down h16).down h18)
    let h34 := ((h28.call (((h12.here).down h16).down h18)).call ((h16.here).down h18)).call (h18.here)
    let h40 := (((((h1.here).down h8).down h10).down h12).down h16).down h18
    let h45 := h10.every (h12.every (h16.every (h18.every (((Built.less.localize h18.plus).call h34).call h40))))
    exact (h1.lam (h8.lam h45))
  omega

theorem Live.sim_Partite_Shows {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Partite.Shows (A i)) (1000000000000*u0 + 1000000000000) := by
  apply Live.bump
  · let h1 := Area.nat.localize e
    let h3 := Area.nat.localize h1.plus
    let h6 := (zA.down h1).down h3
    let h7 := h6.list
    let h9 := Area.nat.localize h7.plus
    let h10 := h6.down h7
    let h15 := h9.arr (h9.arr (h10.arr (h10.arr (Area.prop.localize h7.plus))))
    let h17 := Area.nat.localize h15.plus
    let h18 := h10.down h15
    let h22 := h17.arr (h17.arr (h18.arr (h18.arr h17)))
    let h23 := h22.here
    let h24 := h18.down h22
    let h29 := ((((h1.here).down h3).down h7).down h15).down h22
    let h32 := Area.nat.localize h22.plus
    let h33 := h32.arr h32
    let h34 := h33.here
    let h40 := h29.down h33
    let h44 := (((Built.sim_Ramsey_demand.localize h33.plus).call h40).call (Live.nat 2 h33.plus)).call h34
    let h48 := h34.call (((Built.sub.localize h33.plus).call h44).call (Live.nat 1 h33.plus))
    let h54 := ((Built.less.localize h33.plus).call h48).call (((((h3.here).down h7).down h15).down h22).down h33)
    let h55 := Area.nat.localize h33.plus
    let h57 := Area.nat.localize h55.plus
    let h60 := h57.arr (h57.arr (Area.prop.localize h55.plus))
    let h65 := ((h24.down h33).down h55).down h60
    let h66 := (Area.nat.localize h60.plus).arr h65
    let h68 := Area.nat.localize h66.plus
    let h69 := h68.here
    let h79 := (((((((h7.here).down h15).down h22).down h33).down h55).down h60).down h66).down h68
    let h81 := (h66.here).down h68
    let h85 := Area.nat.localize h68.plus
    let h86 := h85.here
    let h87 := Built.less.localize h85.plus
    let h88 := h69.down h85
    let h97 := ((((h40.down h55).down h60).down h66).down h68).down h85
    let h105 := ((((h34.down h55).down h60).down h66).down h68).down h85
    let h106 := (((Built.sim_Ramsey_demand.localize h85.plus).call h97).call (Live.nat 2 h85.plus)).call h105
    let h115 := h105.call h88
    let h116 := ((((((((h15.here).down h22).down h33).down h55).down h60).down h66).down h68).down h85).call h115
    let h117 := h105.call h86
    let h119 := h81.down h85
    let h120 := h119.call h88
    let h122 := h119.call h86
    let h128 := (((((h60.here).down h66).down h68).down h85).call h88).call h86
    let h137 := (((((((h23.down h33).down h55).down h60).down h66).down h68).down h85).call h115).call h117
    let h145 := h128.imp (((h137.call h120).call h122).is (((((h55.here).down h60).down h66).down h68).down h85))
    let h147 := ((h87.call h86).call h106).imp (((((h116.call h117).call h120).call h122).iff h128).and h145)
    let h150 := h68.every (h85.every (((h87.call h88).call h86).imp h147))
    let h152 := h66.any ((h68.every (((Live.mem ((h65.down h66).down h68)).call h79).call (h81.call h69))).and h150)
    let h157 := h33.any (((Built.sim_Increases.localize h33.plus).call h34).and (h54.and (h55.any (h60.every h152))))
    let h162 := h3.lam (h7.lam (h15.lam (h22.every ((((Live.sim_Partite_Valid h24).call h29).call h23).imp h157))))
    exact (h1.lam h162)
  omega

def linksOn (X : Type) (n t k : Nat) :=
  ∃ (L : List X) (G : TreeColors.Partite.Links X),
    L ≠ [] ∧ k * L.length = t ∧ TreeColors.Partite.Shows n k L G

theorem Live.linksOn {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => linksOn (A i)) (100000000000000*u0 + 100000000000000) := by
  apply Live.bump
  · let h1 := Area.nat.localize e
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h9 := ((zA.down h1).down h3).down h5
    let h10 := h9.list
    let h12 := Area.nat.localize h10.plus
    let h13 := h9.down h10
    let h18 := h12.arr (h12.arr (h13.arr (h13.arr (Area.prop.localize h10.plus))))
    let h20 := (h10.here).down h18
    let h21 := h13.down h18
    let h27 := ((h5.here).down h10).down h18
    let h34 := (((h3.here).down h5).down h10).down h18
    let h42 := ((Live.sim_Partite_Shows h21).call (((((h1.here).down h3).down h5).down h10).down h18)).call h27
    let h44 := (h42.call h20).call (h18.here)
    let h45 := ((((Built.mul.localize h18.plus).call h27).call ((Live.length h21).call h20)).is h34).and h44
    exact (h1.lam (h3.lam (h5.lam (h10.any (h18.any (((h20.is (Live.nil h21)).neg).and h45))))))
  omega

theorem Built.sim_Partite_supports : Built TreeColors.Partite.supports (10^17) := by
  let e := fun _ : Unit => digit 0
  let v := consE (consE (consE e Nat) Nat) Nat
  let A := fun j : PSigma (fun _ : PSigma (fun _ : PSigma (fun _ : PSigma (fun _ : Unit => Nat) => Nat) => Nat) => Type) => j.2
  letI za : ∀ i, Code (A i) := fun i => asToken (A i)
  have x : Zone (consE v Type) A 2 := Trace.cells (A:=A) (Trace.var v (fun _ => Type))
  let l := (((Routed.var e Nat).wk Nat).wk Nat).wk Type
  let m := ((Routed.var (consE e Nat) Nat).wk Nat).wk Type
  let r := (Routed.var (consE (consE e Nat) Nat) Nat).wk Type
  have q := (((Live.linksOn x).call l.live).call m.live).call r.live
  have a := Routed.any (e:=v) (α:=Type) Area.type q.routed
  have b := Routed.any (e:=consE (consE e Nat) Nat) (α:=Nat) Area.nat a
  have c := Routed.lam (e:=consE e Nat) (α:=Nat) Area.nat b
  have d := Routed.lam (e:=e) (α:=Nat) Area.nat c
  exact Built.grow d (by decide)

theorem Built.sim_Partite_size : Built (@TreeColors.Partite.size) (10000000000000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h6 := (Built.mini.localize h1.plus).call ((Built.sim_Partite_supports.localize h1.plus).call (h1.here))
    exact Live.close (h1.lam h6)
  decide

theorem Built.sim_fortyEighthEntry : Built (@TreeColors.fortyEighthEntry) (1000000000000000000000000000000000000000000000000000000000000000) := by
  apply Built.grow
  · let h2 := Built.sim_fortySeventhEntry.localize (fun _ : Unit => digit 0)
    exact Live.close ((Built.sim_Partite_size.localize (fun _ : Unit => digit 0)).call h2)
  decide

theorem victory48 : 2^TreeColors.fortyEighthEntry < capacitor :=
  affordable Built.sim_fortyEighthEntry (q:=252) (by decide) (by decide)

end
end Kinetic
