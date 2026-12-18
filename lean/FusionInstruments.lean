import FusionConnectors

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
section
universe u
variable [Vessel (Type u)] [Vessel Sample.{u}]

structure Kit : Prop where
  level : Domain (Type u) 1
  token : Domain Sample.{u} 1
  tag : Source (fun t : Sample.{u} => t.1) 1
  prod : Source (@Prod.{u,u}) 1
  arrow : Source (fun A B : Type u => (A → B)) 1
  list : Source (@List.{u}) 1
  tuple : Source (@combine.{u}) 1
  fix : Source (@constant.{u}) 1
  empty : Source (@seriesOf.{u}) 1
  extend : Source (@pushInto.{u}) 1
  act : Source (@applyAt.{u}) 1

namespace Kit
variable (b : Kit.{u})
include b

theorem data : Domain Contents.{u} 5 :=
  b.token.prod (b.level.prod (b.token.prod (b.token.prod b.level)))

theorem ok : Source valid.{u} 50 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Sample.{u} × ((Type u) × (Sample.{u} × (Sample.{u} × (Type u)))))
  have r2 := here s (Sample.{u} × ((Type u) × (Sample.{u} × (Sample.{u} × (Type u)))))
  have d3 := b.token.prod b.level
  have d4 := b.token.prod d3
  have d5 := b.level.prod d4
  have r6 := r2.snd b.token d5
  have r7 := r6.snd b.level d4
  have r8 := r7.fst b.token d3
  have r9 := (b.tag).use s1
  have r10 := r9.ap r8 b.level
  have r11 := r2.fst b.token d5
  have r12 := r9.ap r11 b.level
  have r13 := r6.fst b.level d4
  have r14 := (b.arrow).use s1
  have d15 := b.level.fn b.level
  have r16 := r14.ap r12 d15
  have r17 := r16.ap r13 b.level
  have r18 := r10.test r17
  have r19 := r7.snd b.token d3
  have r20 := r19.fst b.token b.level
  have r21 := r9.ap r20 b.level
  have r22 := (b.list).use s1
  have r23 := r22.ap r12 b.level
  have r24 := r21.test r23
  have r25 := r18.both r24
  have d26 := b.token.prod d5
  have r27 := d26.lam Domain.logic r25
  exact r27.weaken (by decide)

theorem socket : Domain Socket.{u} 51 := (b.data.subtype b.ok).new rfl

theorem contents : Source (@dataOf.{u}) 60 := by
  intro α β
  let s := openLab α β
  have x : Hit (push s Socket.{u}) (fun i => tagged i.2) 1 :=
    repack (here s Socket.{u}) (fun _ => rfl)
  exact (b.socket.lam b.data (x.val b.data b.ok)).weaken (by decide)

theorem ident : Source (fun V : Type u => vial (@id V)) 90 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Type u)
  have r2 := here s (Type u)
  let s3 := push s1 Sample.{u}
  have r4 := here s1 Sample.{u}
  have r5 := (b.tag).use s3
  have r6 := r5.ap r4 b.level
  have r7 := (b.arrow).use s3
  have r8 := r2.under Sample.{u}
  have d9 := b.level.fn b.level
  have r10 := r7.ap r8 d9
  have r11 := r10.ap r8 b.level
  have r12 := r6.test r11
  let s13 := push s3 Sample.{u}
  have r14 := here s3 Sample.{u}
  have r15 := (b.tag).use s13
  have r16 := r15.ap r14 b.level
  have r17 := r8.under Sample.{u}
  have r18 := r16.test r17
  have r19 := (b.act).use s13
  have d20 := b.level.fn b.token
  have d21 := b.token.fn d20
  have r22 := r19.ap r14 d21
  have r23 := r4.under Sample.{u}
  have r24 := r22.ap r23 d20
  have r25 := r24.ap r17 b.token
  have r26 := r25.test r14
  have r27 := r18.imp r26
  have r28 := b.token.all r27
  have r29 := r12.both r28
  have r30 := b.token.solve r29 (out:=fun i => vial (@id i.2)) (fun i => identityOnly i.2)
  have r31 := b.level.lam b.token r30
  exact r31.weaken (by decide)

theorem closed {x : Socket.{u}} {k} (h : Source (dataOf x) k) :
    Source x (max 50 k+1) := by
  intro α β
  have z : Hit (openLab α β) (fun _ => (tagged x).val) k := h α β
  have y := Hit.wrap (s:=openLab α β) (pred:=valid.{u}) (x:=fun _ => tagged x) z b.ok
  exact repack y fun _ => rfl


theorem origin (base : Source (vial (ULift.up.{u} 0)) 10) :
    Source vacant.{u} 150 := by
  have v := (b.tag.ap base b.level)
  have g := b.ident.ap v b.token
  have l := b.empty.ap v b.token
  have f : Source (dataOf vacant.{u}) 140 := by
    intro α β
    exact ((base α β).pair ((v α β).pair ((g α β).pair
      ((l α β).pair (v α β))))).weaken (by decide)
  exact (b.closed f).weaken (by decide)

end Kit
end

theorem lab0 : Kit.{0} :=
  Kit.mk.{0} ground0 samples0 design0 duo0 mapsTo0 array0 combine0 constant0 seriesOf0 pushInto0 applyAt0
theorem sockets0 : Domain Socket.{0} 51 := lab0.socket

theorem lab1 : Kit.{1} :=
  Kit.mk.{1} ground1 samples1 design1 duo1 mapsTo1 array1 combine1 constant1 seriesOf1 pushInto1 applyAt1
theorem sockets1 : Domain Socket.{1} 51 := lab1.socket

theorem lab2 : Kit.{2} :=
  Kit.mk.{2} ground2 samples2 design2 duo2 mapsTo2 array2 combine2 constant2 seriesOf2 pushInto2 applyAt2
theorem sockets2 : Domain Socket.{2} 51 := lab2.socket

theorem lab3 : Kit.{3} :=
  Kit.mk.{3} ground3 samples3 design3 duo3 mapsTo3 array3 combine3 constant3 seriesOf3 pushInto3 applyAt3
theorem sockets3 : Domain Socket.{3} 51 := lab3.socket

end
end Fusion.Bridge
