import FusionSensors

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem connectors : Domain Connectors 56 := by
  have u := messages.prod (Domain.num.prod (sockets0.prod (sockets1.prod (sockets2.prod sockets3))))
  exact u.weaken (n:=56) (by decide)
theorem ports : Domain UnitPort 56 := connectors.new rfl
theorem endpoints : Domain Endpoints 58 := by
  have u := (Domain.num.fn messages).prod (Domain.num.fn ports)
  exact u.weaken (n:=58) (by decide)
theorem site : Domain Site 58 := endpoints.new rfl

theorem readPins : Source pins 60 := by
  intro α β
  exact (ports.lam connectors (repack (here (openLab α β) UnitPort)
    (g:=fun i => pins i.2) fun _ => rfl)).weaken (n:=60) (by decide)

theorem readEnds : Source ends 64 := by
  intro α β
  exact (site.lam endpoints (repack (here (openLab α β) Site)
    (g:=fun i => ends i.2) fun _ => rfl)).weaken (n:=64) (by decide)

theorem lifted44 : Source (@takeUp.{4,4}) 1 :=
  supplied (useKit (show exchange.{4,4} ∈ recipes from
    List.mem_append_right _ (show exchange.{4,4} ∈ strata from by
      iterate 36 apply List.mem_cons_of_mem
      exact List.mem_cons_self)) List.mem_cons_self)

theorem wire0 : Source wire₀ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{0}
  have r2 := here s Sample.{0}
  have r3 := (Fusion.number 0).use s1
  have v := (case0.use s1).ap r2 samples1
  have r4 := lifted14.use s1
  have r5 := r4.ap v samples4
  have r6 := r3.pair r5
  have r7 := (mail marks).use s1
  have r8 := r7.ap r6 messages
  have r9 := samples0.lam messages r8
  exact r9.weaken (n:=40) (by decide)

theorem wire1 : Source wire₁ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{1}
  have r2 := here s Sample.{1}
  have r3 := (Fusion.number 1).use s1
  have v := (case1.use s1).ap r2 samples2
  have r4 := lifted24.use s1
  have r5 := r4.ap v samples4
  have r6 := r3.pair r5
  have r7 := (mail marks).use s1
  have r8 := r7.ap r6 messages
  have r9 := samples1.lam messages r8
  exact r9.weaken (n:=40) (by decide)

theorem wire2 : Source wire₂ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{2}
  have r2 := here s Sample.{2}
  have r3 := (Fusion.number 2).use s1
  have v := (case2.use s1).ap r2 samples3
  have r4 := lifted34.use s1
  have r5 := r4.ap v samples4
  have r6 := r3.pair r5
  have r7 := (mail marks).use s1
  have r8 := r7.ap r6 messages
  have r9 := samples2.lam messages r8
  exact r9.weaken (n:=40) (by decide)

theorem wire3 : Source wire₃ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{3}
  have r2 := here s Sample.{3}
  have r3 := (Fusion.number 3).use s1
  have v := (case3.use s1).ap r2 samples4
  have r4 := lifted44.use s1
  have r5 := r4.ap v samples4
  have r6 := r3.pair r5
  have r7 := (mail marks).use s1
  have r8 := r7.ap r6 messages
  have r9 := samples3.lam messages r8
  exact r9.weaken (n:=40) (by decide)

theorem wire4 : Source wire₄ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{4}
  have r2 := here s Sample.{4}
  have r3 := (Fusion.number 4).use s1
  have r4 := r3.pair r2
  have r5 := (mail marks).use s1
  have r6 := r5.ap r4 messages
  have r7 := samples4.lam messages r6
  exact r7.weaken (n:=40) (by decide)

theorem numbered : Source Canopy.number 80 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := (supplied in6_5).use s1
  have r4 := r3.ap r2 samples0
  have r5 := wire0.use s1
  have r6 := r5.ap r4 messages
  have r7 := Domain.num.lam messages r6
  exact r7.weaken (n:=80) (by decide)

theorem empty0 : Source vacant.{0} 150 :=
  lab0.origin (((lifted00.ap ((supplied in6_5).ap (Fusion.number 0) samples0) samples0)).weaken (by decide))

theorem empty1 : Source vacant.{1} 150 :=
  lab1.origin (((lifted01.ap ((supplied in6_5).ap (Fusion.number 0) samples0) samples1)).weaken (by decide))

theorem empty2 : Source vacant.{2} 150 :=
  lab2.origin (((lifted02.ap ((supplied in6_5).ap (Fusion.number 0) samples0) samples2)).weaken (by decide))

theorem empty3 : Source vacant.{3} 150 :=
  lab3.origin (((lifted03.ap ((supplied in6_5).ap (Fusion.number 0) samples0) samples3)).weaken (by decide))

theorem dock : Source (pins rest) 200 := by
  intro α β
  let s := openLab α β
  have r1 := (Fusion.number 0).use s
  have r2 := numbered.use s
  have r3 := r2.ap r1 messages
  have r4 := empty0.use s
  have r5 := empty1.use s
  have r6 := empty2.use s
  have r7 := empty3.use s
  have r8 := r6.pair r7
  have r9 := r5.pair r8
  have r10 := r4.pair r9
  have r11 := r1.pair r10
  have r12 := r3.pair r11
  exact r12.weaken (n:=200) (by decide)

theorem parked : Source rest 200 := dock.relabel rfl

theorem located : Source (fun n => ends (station n)) 260 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r5 := numbered.use s3
  have r6 := r2.under Nat
  have r7 := r5.ap r6 messages
  have r8 := Domain.num.lam messages r7
  have r9 := parked.use s3
  have r10 := Domain.num.lam ports r9
  have r11 := r8.pair r10
  have d12 := Domain.num.fn messages
  have d13 := Domain.num.fn ports
  have d14 := d12.prod d13
  have r15 := Domain.num.lam d14 r11
  exact r15.weaken (n:=260) (by decide)

theorem stationReady : Source station 260 := located.relabel rfl

end
end Fusion.Bridge
