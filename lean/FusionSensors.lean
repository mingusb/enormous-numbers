import FusionCombinations

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
universe u
namespace Kit
variable [Vessel (Type u)] [Vessel Sample.{u}] (b : Kit.{u})
include b

theorem readCurrent : Source (fun x : Socket.{u} => box (x.link.2 x.current.2)) 120 := by
  intro α β
  let s := openLab α β
  let s1 := push s Socket.{u}
  have r2 := here s Socket.{u}
  have r3 := (b.contents).use s1
  have d4 := b.token.prod b.level
  have d5 := b.token.prod d4
  have d6 := b.level.prod d5
  have d7 := b.token.prod d6
  have r8 := r3.ap r2 d7
  have r9 := r8.fst b.token d6
  have r10 := r8.snd b.token d6
  have r11 := r10.snd b.level d5
  have r12 := r11.fst b.token d4
  have r13 := r10.fst b.level d5
  have r14 := (b.act).use s1
  have d15 := b.level.fn b.token
  have d16 := b.token.fn d15
  have r17 := r14.ap r9 d16
  have r18 := r17.ap r12 d15
  have r19 := r18.ap r13 b.token
  have r20 := b.socket.lam b.token r19
  refine Hit.weaken (Hit.eqn r20 ?_) (by decide)
  intro _;funext x;exact extracted x

theorem readMemory : Source (fun x : Socket.{u} => box (x.current.2 :: x.memory)) 120 := by
  intro α β
  let s := openLab α β
  let s1 := push s Socket.{u}
  have r2 := here s Socket.{u}
  have r3 := (b.contents).use s1
  have d4 := b.token.prod b.level
  have d5 := b.token.prod d4
  have d6 := b.level.prod d5
  have d7 := b.token.prod d6
  have r8 := r3.ap r2 d7
  have r9 := r8.fst b.token d6
  have r10 := r8.snd b.token d6
  have r11 := r10.snd b.level d5
  have r12 := r11.snd b.token d4
  have r13 := r12.fst b.token b.level
  have r14 := (b.extend).use s1
  have d15 := b.token.fn b.token
  have r16 := r14.ap r9 d15
  have r17 := r16.ap r13 b.token
  have r18 := b.socket.lam b.token r17
  refine Hit.weaken (Hit.eqn r18 ?_) (by decide)
  intro _;funext x;exact prefixed x

theorem one : Source singles.{u} 200 := by
  intro α β
  let s := openLab α β
  let s1 := push s Socket.{u}
  have r2 := here s Socket.{u}
  let s3 := push s1 Socket.{u}
  have r5 := (b.contents).use s3
  have r6 := r2.under Socket.{u}
  have d7 := b.token.prod b.level
  have d8 := b.token.prod d7
  have d9 := b.level.prod d8
  have d10 := b.token.prod d9
  have r11 := r5.ap r6 d10
  have r12 := r11.fst b.token d9
  have r13 := b.socket.lam b.token r12
  have d14 := b.socket.fn b.token
  have r15 := b.socket.lam d14 r13
  have r16 := (b.readCurrent).use s3
  have r17 := r16.ap r6 b.token
  have r18 := b.socket.lam b.token r17
  have r19 := b.socket.lam d14 r18
  have r20 := r11.snd b.token d9
  have r21 := r20.snd b.level d8
  have r22 := r21.fst b.token d7
  have r23 := b.socket.lam b.token r22
  have r24 := b.socket.lam d14 r23
  have r25 := r21.snd b.token d7
  have r26 := r25.fst b.token b.level
  have r27 := b.socket.lam b.token r26
  have r28 := b.socket.lam d14 r27
  have r29 := (b.readMemory).use s3
  have r30 := r29.ap r6 b.token
  have r31 := b.socket.lam b.token r30
  have r32 := b.socket.lam d14 r31
  have r33 := r25.snd b.token b.level
  have r34 := (b.empty).use s3
  have r35 := r34.ap r33 b.token
  have r36 := b.socket.lam b.token r35
  have r37 := b.socket.lam d14 r36
  have r38 := (b.fix).use s3
  have r39 := r38.ap r12 b.token
  have r40 := b.socket.lam b.token r39
  have r41 := b.socket.lam d14 r40
  have d42 := b.socket.fn d14
  have r43 := (d42.emptyList).use s
  have r44 := r41.cons r43
  have r45 := r37.cons r44
  have r46 := r32.cons r45
  have r47 := r28.cons r46
  have r48 := r24.cons r47
  have r49 := r19.cons r48
  have r50 := r15.cons r49
  exact r50.weaken (by decide)

theorem wires : Source channels.{u} 120 := by
  intro α β
  let s := openLab α β
  let s1 := push s Socket.{u}
  have r2 := here s Socket.{u}
  let s3 := push s1 Socket.{u}
  have r5 := (b.contents).use s3
  have r6 := r2.under Socket.{u}
  have d7 := b.token.prod b.level
  have d8 := b.token.prod d7
  have d9 := b.level.prod d8
  have d10 := b.token.prod d9
  have r11 := r5.ap r6 d10
  have r12 := r11.fst b.token d9
  have r13 := (b.tag).use s3
  have r14 := r13.ap r12 b.level
  have r15 := b.socket.lam b.level r14
  have d16 := b.socket.fn b.level
  have r17 := b.socket.lam d16 r15
  have r18 := r11.snd b.token d9
  have r19 := r18.fst b.level d8
  have r20 := b.socket.lam b.level r19
  have r21 := b.socket.lam d16 r20
  have r22 := r18.snd b.level d8
  have r23 := r22.snd b.token d7
  have r24 := r23.snd b.token b.level
  have r25 := b.socket.lam b.level r24
  have r26 := b.socket.lam d16 r25
  have d27 := b.socket.fn d16
  have r28 := (d27.emptyList).use s
  have r29 := r26.cons r28
  have r30 := r21.cons r29
  have r31 := r17.cons r30
  exact r31.weaken (by decide)

theorem views : Source readings.{u} 600 := by
  intro α β
  let s := openLab α β
  have r1 := (b.one).use s
  have r2 := (b.tuple).use s
  have r3 := (combined b.socket b.token).use s
  have d4 := b.token.fn b.token
  have d5 := b.token.fn d4
  have d6 := b.socket.fn b.token
  have d7 := b.socket.fn d6
  have d8 := d7.list
  have d9 := d5.fn d8
  have r10 := r3.ap r1 d9
  have r11 := r10.ap r2 d8
  have r12 := (d7.append).use s
  have d13 := d8.fn d8
  have r14 := r12.ap r1 d13
  have r15 := r14.ap r11 d8
  exact r15.weaken (by decide)

theorem kinds : Source spaces.{u} 600 := by
  intro α β
  let s := openLab α β
  have r1 := (b.wires).use s
  let s2 := push s (Socket.{u} → (Socket.{u} → (Type u)))
  have r3 := here s (Socket.{u} → (Socket.{u} → (Type u)))
  let s4 := push s2 Socket.{u}
  have r5 := here s2 Socket.{u}
  let s6 := push s4 Socket.{u}
  have r7 := here s4 Socket.{u}
  have r8 := r3.under Socket.{u}
  have r9 := r8.under Socket.{u}
  have r10 := r5.under Socket.{u}
  have d11 := b.socket.fn b.level
  have r12 := r9.ap r10 d11
  have r13 := r12.ap r7 b.level
  have r14 := (b.list).use s6
  have r15 := r14.ap r13 b.level
  have r16 := b.socket.lam b.level r15
  have r17 := b.socket.lam d11 r16
  have d18 := b.socket.fn d11
  have r19 := d18.lam d18 r17
  have r20 := (d18.map d18).use s
  have d21 := d18.list
  have d22 := d21.fn d21
  have r23 := r20.ap r19 d22
  have r24 := r23.ap r1 d21
  have r25 := (b.prod).use s
  have r26 := (combined b.socket b.level).use s
  have d27 := b.level.fn b.level
  have d28 := b.level.fn d27
  have d29 := d28.fn d21
  have r30 := r26.ap r1 d29
  have r31 := r30.ap r25 d21
  have r32 := (b.arrow).use s
  have r33 := r30.ap r32 d21
  have r34 := (d18.append).use s
  have r35 := r34.ap r1 d22
  have r36 := r35.ap r24 d21
  have r37 := r34.ap r36 d22
  have r38 := r37.ap r31 d21
  have r39 := r34.ap r38 d22
  have r40 := r39.ap r33 d21
  exact r40.weaken (by decide)

end Kit

end
end Fusion.Bridge
