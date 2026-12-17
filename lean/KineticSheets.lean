import KineticDeal

namespace Kinetic
open Classical TreeColors.Relabel TreeColors.Ideals
noncomputable section
universe u

instance : Code Sheet where
  send x := pair (send x.1) (send x.2)
  exact := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl : i = j := Code.exact (pairEq.mp h).1
    exact congrArg (Sigma.mk i) (Code.exact (pairEq.mp h).2)

theorem Zone.sheets {ι : Sort u} (e : ι → Signal) :
    Zone (line e (fun _ => Nat)) (fun i => Poly i.2) 100000 := by
  let a := Area.nat.localize e
  let b := a.here.bounded.arr (Area.nat.localize a.plus)
  exact (b.arr (Area.bool.localize a.plus)).bump (by omega)

theorem Built.sheet_mk : Built (@Sigma.mk Nat Poly) 200000 := by
  let e := fun _ : Unit => digit 0
  let d := Area.nat.localize e
  let z := Zone.sheets e
  have q : Live z.plus (fun i => (⟨i.1.2,i.2⟩ : Sheet)) 5 :=
    (d.here.down z).wire.pair z.here.wire
  exact (d.lam (z.lam q)).close.grow (by decide)

theorem Area.sim_Relabel_Sheet : Area Sheet 1000000 := by
  let e := fun _ : Unit => digit 0
  let d := Area.nat.localize (extend e)
  let z := Zone.sheets (extend e)
  let t := (d.here.down z).wire.pair z.here.wire
  let p := t.measure (((Trace.input e).wk (fun _ => Nat)).wk (fun i => Poly i.2))
  have v := Tells.witness (e:=d.plus) (A:=fun i => Poly i.2)
    (P:=fun i x => send (⟨i.2,x⟩ : Sheet) = i.1.2) z.wire p
  have u := Tells.witness (e:=extend e) (A:=fun _ => Nat)
    (P:=fun i n => ∃ x, send (⟨n,x⟩ : Sheet) = i.2) d.wire v
  apply (u.toPort.eq (y:=fun _ => field Sheet) ?_).grow
  · decide
  intro _
  apply congrArg port
  funext x
  exact propext ⟨fun ⟨n,y,p⟩ => ⟨⟨n,y⟩,p⟩,fun ⟨⟨n,y⟩,p⟩ => ⟨n,y,p⟩⟩

theorem Built.sheet_fst : Built (@Sigma.fst Nat Poly) 2000000 := by
  let z := Area.sim_Relabel_Sheet.localize (fun _ : Unit => digit 0)
  have t : Live z.plus (fun j => j.2.1) 2 :=
    z.here.wire.l.eq fun j => leftPair (send j.2.1) (send j.2.2)
  exact (z.lam t).close.grow (by decide)

theorem Built.sheet_snd : Built (@Sigma.snd Nat Poly) 2000000 := by
  let z := Area.sim_Relabel_Sheet.localize (fun _ : Unit => digit 0)
  have t : Live z.plus (fun j => j.2.2) 2 :=
    z.here.wire.r.eq fun j => rightPair (send j.2.1) (send j.2.2)
  exact (z.lam t).close.grow (by decide)

end
end Kinetic
