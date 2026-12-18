import FusionDocks

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
universe u
def readBoth (f : Sample.{u} → Message) (g : Type u → Message) :
    List (Sensor Socket.{u} Message) :=
  (spaces.map fun r x y => g (r x y)) ++
  (readings.map fun r x y => f (r x y))

def readAll (f : Sample.{u} → Message) (g : Type u → Message)
    (h : Sample.{u} → Message) : List (Sensor Socket.{u} Message) :=
  (readings.map fun r x y => f (r x y)) ++
  (spaces.map fun r x y => g (r x y)) ++
  (readings.map fun r x y => h (r x y))

namespace Kit
variable [Vessel (Type u)] [Vessel Sample.{u}] (b : Kit.{u})
include b

theorem refineBoth : Source (@readBoth.{u}) 750 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Sample.{u} → Message)
  have r2 := here s (Sample.{u} → Message)
  let s3 := push s1 ((Type u) → Message)
  have r4 := here s1 ((Type u) → Message)
  let s5 := push s3 (Socket.{u} → (Socket.{u} → (Type u)))
  have r6 := here s3 (Socket.{u} → (Socket.{u} → (Type u)))
  let s7 := push s5 Socket.{u}
  have r8 := here s5 Socket.{u}
  have r10 := here s7 Socket.{u}
  have r11 := r6.under Socket.{u}
  have r12 := r11.under Socket.{u}
  have r13 := r8.under Socket.{u}
  have d14 := b.socket.fn b.level
  have r15 := r12.ap r13 d14
  have r16 := r15.ap r10 b.level
  have r17 := r4.under (Socket.{u} → (Socket.{u} → (Type u)))
  have r18 := r17.under Socket.{u}
  have r19 := r18.under Socket.{u}
  have r20 := r19.ap r16 messages
  have r21 := b.socket.lam messages r20
  have d22 := b.socket.fn messages
  have r23 := b.socket.lam d22 r21
  have d24 := b.socket.fn d14
  have d25 := b.socket.fn d22
  have r26 := d24.lam d25 r23
  have r27 := (b.kinds).use s3
  have r28 := (d24.map d25).use s3
  have d29 := d24.list
  have d30 := d25.list
  have d31 := d29.fn d30
  have r32 := r28.ap r26 d31
  have r33 := r32.ap r27 d30
  let s34 := push s3 (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r35 := here s3 (Socket.{u} → (Socket.{u} → Sample.{u}))
  let s36 := push s34 Socket.{u}
  have r37 := here s34 Socket.{u}
  have r39 := here s36 Socket.{u}
  have r40 := r35.under Socket.{u}
  have r41 := r40.under Socket.{u}
  have r42 := r37.under Socket.{u}
  have d43 := b.socket.fn b.token
  have r44 := r41.ap r42 d43
  have r45 := r44.ap r39 b.token
  have r46 := r2.under ((Type u) → Message)
  have r47 := r46.under (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r48 := r47.under Socket.{u}
  have r49 := r48.under Socket.{u}
  have r50 := r49.ap r45 messages
  have r51 := b.socket.lam messages r50
  have r52 := b.socket.lam d22 r51
  have d53 := b.socket.fn d43
  have r54 := d53.lam d25 r52
  have r55 := (b.views).use s3
  have r56 := (d53.map d25).use s3
  have d57 := d53.list
  have d58 := d57.fn d30
  have r59 := r56.ap r54 d58
  have r60 := r59.ap r55 d30
  have r61 := (d25.append).use s3
  have d62 := d30.fn d30
  have r63 := r61.ap r33 d62
  have r64 := r63.ap r60 d30
  have d65 := b.level.fn messages
  have r66 := d65.lam d30 r64
  have d67 := b.token.fn messages
  have d68 := d65.fn d30
  have r69 := d67.lam d68 r66
  exact r69.weaken (n:=750) (by decide)

theorem refineAll : Source (@readAll.{u}) 750 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Sample.{u} → Message)
  have r2 := here s (Sample.{u} → Message)
  let s3 := push s1 ((Type u) → Message)
  have r4 := here s1 ((Type u) → Message)
  let s5 := push s3 (Sample.{u} → Message)
  have r6 := here s3 (Sample.{u} → Message)
  let s7 := push s5 (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r8 := here s5 (Socket.{u} → (Socket.{u} → Sample.{u}))
  let s9 := push s7 Socket.{u}
  have r10 := here s7 Socket.{u}
  have r12 := here s9 Socket.{u}
  have r13 := r8.under Socket.{u}
  have r14 := r13.under Socket.{u}
  have r15 := r10.under Socket.{u}
  have d16 := b.socket.fn b.token
  have r17 := r14.ap r15 d16
  have r18 := r17.ap r12 b.token
  have r19 := r2.under ((Type u) → Message)
  have r20 := r19.under (Sample.{u} → Message)
  have r21 := r20.under (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r22 := r21.under Socket.{u}
  have r23 := r22.under Socket.{u}
  have r24 := r23.ap r18 messages
  have r25 := b.socket.lam messages r24
  have d26 := b.socket.fn messages
  have r27 := b.socket.lam d26 r25
  have d28 := b.socket.fn d16
  have d29 := b.socket.fn d26
  have r30 := d28.lam d29 r27
  have r31 := (b.views).use s5
  have r32 := (d28.map d29).use s5
  have d33 := d28.list
  have d34 := d29.list
  have d35 := d33.fn d34
  have r36 := r32.ap r30 d35
  have r37 := r36.ap r31 d34
  let s38 := push s5 (Socket.{u} → (Socket.{u} → (Type u)))
  have r39 := here s5 (Socket.{u} → (Socket.{u} → (Type u)))
  let s40 := push s38 Socket.{u}
  have r41 := here s38 Socket.{u}
  have r43 := here s40 Socket.{u}
  have r44 := r39.under Socket.{u}
  have r45 := r44.under Socket.{u}
  have r46 := r41.under Socket.{u}
  have d47 := b.socket.fn b.level
  have r48 := r45.ap r46 d47
  have r49 := r48.ap r43 b.level
  have r50 := r4.under (Sample.{u} → Message)
  have r51 := r50.under (Socket.{u} → (Socket.{u} → (Type u)))
  have r52 := r51.under Socket.{u}
  have r53 := r52.under Socket.{u}
  have r54 := r53.ap r49 messages
  have r55 := b.socket.lam messages r54
  have r56 := b.socket.lam d26 r55
  have d57 := b.socket.fn d47
  have r58 := d57.lam d29 r56
  have r59 := (b.kinds).use s5
  have r60 := (d57.map d29).use s5
  have d61 := d57.list
  have d62 := d61.fn d34
  have r63 := r60.ap r58 d62
  have r64 := r63.ap r59 d34
  have r65 := r6.under (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r66 := r65.under Socket.{u}
  have r67 := r66.under Socket.{u}
  have r68 := r67.ap r18 messages
  have r69 := b.socket.lam messages r68
  have r70 := b.socket.lam d26 r69
  have r71 := d28.lam d29 r70
  have r72 := r32.ap r71 d35
  have r73 := r72.ap r31 d34
  have r74 := (d29.append).use s5
  have d75 := d34.fn d34
  have r76 := r74.ap r37 d75
  have r77 := r76.ap r64 d34
  have r78 := r74.ap r77 d75
  have r79 := r78.ap r73 d34
  have d80 := b.token.fn messages
  have r81 := d80.lam d34 r79
  have d82 := b.level.fn messages
  have d83 := d80.fn d34
  have r84 := d82.lam d83 r81
  have d85 := d82.fn d83
  have r86 := d80.lam d85 r84
  exact r86.weaken (n:=750) (by decide)

theorem collect : Source (@fromSocket.{u}) 130 := by
  intro α β
  let s := openLab α β
  let s1 := push s (UnitPort → Socket.{u})
  have r2 := here s (UnitPort → Socket.{u})
  let s3 := push s1 (List (Socket.{u} → (Socket.{u} → Message)))
  have r4 := here s1 (List (Socket.{u} → (Socket.{u} → Message)))
  let s5 := push s3 (Socket.{u} → (Socket.{u} → Message))
  have r6 := here s3 (Socket.{u} → (Socket.{u} → Message))
  let s7 := push s5 UnitPort
  have r8 := here s5 UnitPort
  have r10 := here s7 UnitPort
  have r11 := r2.under (List (Socket.{u} → (Socket.{u} → Message)))
  have r12 := r11.under (Socket.{u} → (Socket.{u} → Message))
  have r13 := r12.under UnitPort
  have r14 := r13.under UnitPort
  have r15 := r8.under UnitPort
  have r16 := r14.ap r15 b.socket
  have r17 := r14.ap r10 b.socket
  have r18 := r6.under UnitPort
  have r19 := r18.under UnitPort
  have d20 := b.socket.fn messages
  have r21 := r19.ap r16 d20
  have r22 := r21.ap r17 messages
  have r23 := ports.lam messages r22
  have d24 := ports.fn messages
  have r25 := ports.lam d24 r23
  have d26 := b.socket.fn d20
  have d27 := ports.fn d24
  have r28 := d26.lam d27 r25
  have r29 := (d26.map d27).use s3
  have d30 := d26.list
  have d31 := d27.list
  have d32 := d30.fn d31
  have r33 := r29.ap r28 d32
  have r34 := r33.ap r4 d31
  have r35 := d30.lam d31 r34
  have d36 := ports.fn b.socket
  have r37 := d36.lam d32 r35
  exact r37.weaken (n:=130) (by decide)

end Kit

end
end Fusion.Bridge
