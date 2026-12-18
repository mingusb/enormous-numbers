import FusionProjection

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem hiddenReady : Source hidden 300 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Frame → Prop)
  have r2 := here s (Frame → Prop)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Frame
  have r8 := here s5 Frame
  let s9 := push s7 Frame
  have r10 := here s7 Frame
  have r11 := implantReady.use s9
  have r12 := r8.under Frame
  have d13 := frames.fn frames
  have d14 := Domain.num.fn d13
  have d15 := Domain.num.fn d14
  have r16 := r11.ap r12 d15
  have r17 := r4.under Nat
  have r18 := r17.under Frame
  have r19 := r18.under Frame
  have r20 := r16.ap r19 d14
  have r21 := r6.under Frame
  have r22 := r21.under Frame
  have r23 := r20.ap r22 d13
  have r24 := r23.ap r10 frames
  have r25 := r2.under Nat
  have r26 := r25.under Nat
  have r27 := r26.under Frame
  have r28 := r27.under Frame
  have r29 := r28.ap r24 Domain.logic
  have r30 := frames.some r29
  have r31 := frames.lam Domain.logic r30
  have d32 := frames.fn Domain.logic
  have r33 := Domain.num.lam d32 r31
  have d34 := Domain.num.fn d32
  have r35 := Domain.num.lam d34 r33
  have d36 := Domain.num.fn d34
  have r37 := d32.lam d36 r35
  exact r37.weaken (n:=300) (by decide)

theorem accessTestReady : Source accessible 400 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Frame → Prop)
  have r2 := here s (Frame → Prop)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  let s11 := push s9 Frame
  have r12 := here s9 Frame
  let s13 := push s11 Frame
  have r14 := here s11 Frame
  have r15 := rows.use s13
  have r16 := r12.under Frame
  have d17 := Domain.num.fn columnLane
  have r18 := r15.ap r16 d17
  have r19 := r10.under Frame
  have r20 := r19.under Frame
  have r21 := r18.ap r20 columnLane
  have r22 := (Fusion.number 0).use s13
  have r23 := r15.ap r14 d17
  have r24 := r23.ap r22 columnLane
  have r25 := (lanes.matching).use s13
  have r26 := r4.under Nat
  have r27 := r26.under Nat
  have r28 := r27.under Nat
  have r29 := r28.under Frame
  have r30 := r29.under Frame
  have d31 := columnLane.fn Domain.logic
  have d32 := columnLane.fn d31
  have r33 := r25.ap r30 d32
  have r34 := r33.ap r21 d31
  have r35 := r34.ap r24 Domain.logic
  let s36 := push s13 Frame
  have r37 := here s13 Frame
  let s38 := push s36 Frame
  have r39 := here s36 Frame
  have r40 := implantReady.use s38
  have r41 := r16.under Frame
  have r42 := r41.under Frame
  have d43 := frames.fn frames
  have d44 := Domain.num.fn d43
  have d45 := Domain.num.fn d44
  have r46 := r40.ap r42 d45
  have r47 := r30.under Frame
  have r48 := r47.under Frame
  have r49 := r46.ap r48 d44
  have r50 := r6.under Nat
  have r51 := r50.under Nat
  have r52 := r51.under Frame
  have r53 := r52.under Frame
  have r54 := r53.under Frame
  have r55 := r54.under Frame
  have r56 := r49.ap r55 d43
  have r57 := r56.ap r39 frames
  have r58 := r40.ap r57 d45
  have r59 := r58.ap r48 d44
  have r60 := r8.under Nat
  have r61 := r60.under Frame
  have r62 := r61.under Frame
  have r63 := r62.under Frame
  have r64 := r63.under Frame
  have r65 := r59.ap r64 d43
  have r66 := r37.under Frame
  have r67 := r65.ap r66 frames
  have r68 := r2.under Nat
  have r69 := r68.under Nat
  have r70 := r69.under Nat
  have r71 := r70.under Nat
  have r72 := r71.under Frame
  have r73 := r72.under Frame
  have r74 := r73.under Frame
  have r75 := r74.under Frame
  have r76 := r75.ap r67 Domain.logic
  have r77 := frames.lam Domain.logic r76
  have d78 := frames.fn Domain.logic
  have r79 := frames.lam d78 r77
  have r80 := (accReady frames).use s13
  have r81 := r80.ap r79 d78
  have r82 := r81.ap r14 Domain.logic
  have r83 := r35.both r82
  have r84 := frames.some r83
  have r85 := frames.lam Domain.logic r84
  have r86 := Domain.num.lam d78 r85
  have d87 := Domain.num.fn d78
  have r88 := Domain.num.lam d87 r86
  have d89 := Domain.num.fn d87
  have r90 := Domain.num.lam d89 r88
  have d91 := Domain.num.fn d89
  have r92 := Domain.num.lam d91 r90
  have d93 := Domain.num.fn d91
  have r94 := d78.lam d93 r92
  exact r94.weaken (n:=400) (by decide)

def obeys (u : Scale) (g : Net → Frame → Prop) :=
  (∀ d i j s, g (.equal d i j) s ↔ agree d (row s i) (row s j)) ∧
  (∀ d f i j s, g (.apply d f i j) s ↔ acts useLane d (row s f) (row s i) (row s j)) ∧
  (∀ i j s, g (.after i j) s ↔ natWire s i + 1 = natWire s j) ∧
  (∀ i j k s, g (.sum i j k) s ↔ natWire s i + natWire s j = natWire s k) ∧
  (∀ i j k s, g (.product i j k) s ↔ natWire s i * natWire s j = natWire s k) ∧
  (∀ i j s, g (.probe i j) s ↔ u (natWire s i) = natWire s j) ∧
  (∀ p q s, g (.deny p q) s ↔ ¬ (g p s ∧ g q s)) ∧
  (∀ d i p s, g (.hide d i p) s ↔ hidden (g p) d i s) ∧
  (∀ d i j k p s, g (.access d i j k p) s ↔ accessible (g p) d i j k s)

theorem signalRules (u : Scale) (g : Net → Frame → Prop) :
    obeys u g ↔ g = signal u := by
  constructor
  · rintro ⟨a,b,c,d,e,f,h,t,w⟩
    funext p
    induction p with
    | equal j i k => exact funext fun s => propext (a j i k s)
    | apply i j k l => exact funext fun s => propext (b i j k l s)
    | after i j => exact funext fun s => propext (c i j s)
    | sum i j k => exact funext fun s => propext (d i j k s)
    | product i j k => exact funext fun s => propext (e i j k s)
    | probe i j => exact funext fun s => propext (f i j s)
    | deny p q m n =>
      funext s
      apply propext
      rw [h,m,n,signal]
    | hide j i p m =>
      funext s
      apply propext
      rw [t,m,hiddenTest,signal]
    | access l i j k p m =>
      funext s
      apply propext
      rw [w,m,accessibleTest,signal]
  rintro rfl
  exact ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
    fun d i p s => (hiddenTest (signal u p) d i s).symm,
    fun d i j k p s => (accessibleTest (signal u p) d i j k s).symm⟩

theorem obeysReady : Source obeys 800 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 (Net → (Frame → Prop))
  have r4 := here s1 (Net → (Frame → Prop))
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  let s11 := push s9 Frame
  have r12 := here s9 Frame
  have r13 := equalReady.use s11
  have r14 := r6.under Nat
  have r15 := r14.under Nat
  have r16 := r15.under Frame
  have d17 := Domain.num.fn net
  have d18 := Domain.num.fn d17
  have r19 := r13.ap r16 d18
  have r20 := r8.under Nat
  have r21 := r20.under Frame
  have r22 := r19.ap r21 d17
  have r23 := r10.under Frame
  have r24 := r22.ap r23 net
  have r25 := r4.under Nat
  have r26 := r25.under Nat
  have r27 := r26.under Nat
  have r28 := r27.under Frame
  have d29 := frames.fn Domain.logic
  have r30 := r28.ap r24 d29
  have r31 := r30.ap r12 Domain.logic
  have r32 := rows.use s11
  have d33 := Domain.num.fn columnLane
  have r34 := r32.ap r12 d33
  have r35 := r34.ap r21 columnLane
  have r36 := r34.ap r23 columnLane
  have r37 := (lanes.matching).use s11
  have d38 := columnLane.fn Domain.logic
  have d39 := columnLane.fn d38
  have r40 := r37.ap r16 d39
  have r41 := r40.ap r35 d38
  have r42 := r41.ap r36 Domain.logic
  have r43 := r31.iff r42
  have r44 := frames.all r43
  have r45 := Domain.num.all r44
  have r46 := Domain.num.all r45
  have r47 := Domain.num.all r46
  let s48 := push s9 Nat
  have r49 := here s9 Nat
  let s50 := push s48 Frame
  have r51 := here s48 Frame
  have r52 := applyReady.use s50
  have r53 := r15.under Nat
  have r54 := r53.under Frame
  have d55 := Domain.num.fn d18
  have r56 := r52.ap r54 d55
  have r57 := r20.under Nat
  have r58 := r57.under Frame
  have r59 := r56.ap r58 d18
  have r60 := r10.under Nat
  have r61 := r60.under Frame
  have r62 := r59.ap r61 d17
  have r63 := r49.under Frame
  have r64 := r62.ap r63 net
  have r65 := r27.under Nat
  have r66 := r65.under Frame
  have r67 := r66.ap r64 d29
  have r68 := r67.ap r51 Domain.logic
  have r69 := rows.use s50
  have r70 := r69.ap r51 d33
  have r71 := r70.ap r58 columnLane
  have r72 := r70.ap r61 columnLane
  have r73 := r70.ap r63 columnLane
  have r74 := wireAction.use s50
  have d75 := columnLane.fn d39
  have r76 := r74.ap r54 d75
  have r77 := r76.ap r71 d39
  have r78 := r77.ap r72 d38
  have r79 := r78.ap r73 Domain.logic
  have r80 := r68.iff r79
  have r81 := frames.all r80
  have r82 := Domain.num.all r81
  have r83 := Domain.num.all r82
  have r84 := Domain.num.all r83
  have r85 := Domain.num.all r84
  let s86 := push s7 Frame
  have r87 := here s7 Frame
  have r88 := afterReady.use s86
  have r89 := r14.under Frame
  have r90 := r88.ap r89 d17
  have r91 := r8.under Frame
  have r92 := r90.ap r91 net
  have r93 := r26.under Frame
  have r94 := r93.ap r92 d29
  have r95 := r94.ap r87 Domain.logic
  have r96 := rows.use s86
  have r97 := r96.ap r87 d33
  have r98 := r97.ap r89 columnLane
  have r99 := wireBase.use s86
  have r100 := r99.ap r98 Domain.num
  have r101 := r100.advance
  have r102 := r97.ap r91 columnLane
  have r103 := r99.ap r102 Domain.num
  have r104 := r101.test r103
  have r105 := r95.iff r104
  have r106 := frames.all r105
  have r107 := Domain.num.all r106
  have r108 := Domain.num.all r107
  have r109 := sumReady.use s11
  have r110 := r109.ap r16 d18
  have r111 := r110.ap r21 d17
  have r112 := r111.ap r23 net
  have r113 := r28.ap r112 d29
  have r114 := r113.ap r12 Domain.logic
  have r115 := r34.ap r16 columnLane
  have r116 := wireBase.use s11
  have r117 := r116.ap r115 Domain.num
  have r118 := r116.ap r35 Domain.num
  have r119 := (supplied in5_0).use s11
  have d120 := Domain.num.fn Domain.num
  have r121 := r119.ap r117 d120
  have r122 := r121.ap r118 Domain.num
  have r123 := r116.ap r36 Domain.num
  have r124 := r122.test r123
  have r125 := r114.iff r124
  have r126 := frames.all r125
  have r127 := Domain.num.all r126
  have r128 := Domain.num.all r127
  have r129 := Domain.num.all r128
  have r130 := productReady.use s11
  have r131 := r130.ap r16 d18
  have r132 := r131.ap r21 d17
  have r133 := r132.ap r23 net
  have r134 := r28.ap r133 d29
  have r135 := r134.ap r12 Domain.logic
  have r136 := (supplied in5_2).use s11
  have r137 := r136.ap r117 d120
  have r138 := r137.ap r118 Domain.num
  have r139 := r138.test r123
  have r140 := r135.iff r139
  have r141 := frames.all r140
  have r142 := Domain.num.all r141
  have r143 := Domain.num.all r142
  have r144 := Domain.num.all r143
  have r145 := probeReady.use s86
  have r146 := r145.ap r89 d17
  have r147 := r146.ap r91 net
  have r148 := r93.ap r147 d29
  have r149 := r148.ap r87 Domain.logic
  have r150 := r2.under (Net → (Frame → Prop))
  have r151 := r150.under Nat
  have r152 := r151.under Nat
  have r153 := r152.under Frame
  have r154 := r153.ap r100 Domain.num
  have r155 := r154.test r103
  have r156 := r149.iff r155
  have r157 := frames.all r156
  have r158 := Domain.num.all r157
  have r159 := Domain.num.all r158
  let s160 := push s3 Net
  have r161 := here s3 Net
  let s162 := push s160 Net
  have r163 := here s160 Net
  let s164 := push s162 Frame
  have r165 := here s162 Frame
  have r166 := deny.use s164
  have r167 := r161.under Net
  have r168 := r167.under Frame
  have d169 := net.fn net
  have r170 := r166.ap r168 d169
  have r171 := r163.under Frame
  have r172 := r170.ap r171 net
  have r173 := r4.under Net
  have r174 := r173.under Net
  have r175 := r174.under Frame
  have r176 := r175.ap r172 d29
  have r177 := r176.ap r165 Domain.logic
  have r178 := r175.ap r168 d29
  have r179 := r178.ap r165 Domain.logic
  have r180 := r175.ap r171 d29
  have r181 := r180.ap r165 Domain.logic
  have r182 := r179.both r181
  have r183 := r182.neg
  have r184 := r177.iff r183
  have r185 := frames.all r184
  have r186 := net.all r185
  have r187 := net.all r186
  let s188 := push s7 Net
  have r189 := here s7 Net
  let s190 := push s188 Frame
  have r191 := here s188 Frame
  have r192 := hideReady.use s190
  have r193 := r14.under Net
  have r194 := r193.under Frame
  have d195 := Domain.num.fn d169
  have r196 := r192.ap r194 d195
  have r197 := r8.under Net
  have r198 := r197.under Frame
  have r199 := r196.ap r198 d169
  have r200 := r189.under Frame
  have r201 := r199.ap r200 net
  have r202 := r26.under Net
  have r203 := r202.under Frame
  have r204 := r203.ap r201 d29
  have r205 := r204.ap r191 Domain.logic
  have r206 := r203.ap r200 d29
  have r207 := hiddenReady.use s190
  have d208 := Domain.num.fn d29
  have d209 := Domain.num.fn d208
  have r210 := r207.ap r206 d209
  have r211 := r210.ap r194 d208
  have r212 := r211.ap r198 d29
  have r213 := r212.ap r191 Domain.logic
  have r214 := r205.iff r213
  have r215 := frames.all r214
  have r216 := net.all r215
  have r217 := Domain.num.all r216
  have r218 := Domain.num.all r217
  let s219 := push s48 Net
  have r220 := here s48 Net
  let s221 := push s219 Frame
  have r222 := here s219 Frame
  have r223 := accessReady.use s221
  have r224 := r53.under Net
  have r225 := r224.under Frame
  have d226 := Domain.num.fn d195
  have d227 := Domain.num.fn d226
  have r228 := r223.ap r225 d227
  have r229 := r57.under Net
  have r230 := r229.under Frame
  have r231 := r228.ap r230 d226
  have r232 := r60.under Net
  have r233 := r232.under Frame
  have r234 := r231.ap r233 d195
  have r235 := r49.under Net
  have r236 := r235.under Frame
  have r237 := r234.ap r236 d169
  have r238 := r220.under Frame
  have r239 := r237.ap r238 net
  have r240 := r65.under Net
  have r241 := r240.under Frame
  have r242 := r241.ap r239 d29
  have r243 := r242.ap r222 Domain.logic
  have r244 := r241.ap r238 d29
  have r245 := accessTestReady.use s221
  have d246 := Domain.num.fn d209
  have d247 := Domain.num.fn d246
  have r248 := r245.ap r244 d247
  have r249 := r248.ap r225 d246
  have r250 := r249.ap r230 d209
  have r251 := r250.ap r233 d208
  have r252 := r251.ap r236 d29
  have r253 := r252.ap r222 Domain.logic
  have r254 := r243.iff r253
  have r255 := frames.all r254
  have r256 := net.all r255
  have r257 := Domain.num.all r256
  have r258 := Domain.num.all r257
  have r259 := Domain.num.all r258
  have r260 := Domain.num.all r259
  have r261 := r218.both r260
  have r262 := r187.both r261
  have r263 := r159.both r262
  have r264 := r144.both r263
  have r265 := r129.both r264
  have r266 := r108.both r265
  have r267 := r85.both r266
  have r268 := r47.both r267
  have d269 := net.fn d29
  have r270 := d269.lam Domain.logic r268
  have d271 := d269.fn Domain.logic
  have r272 := d120.lam d271 r270
  exact r272.weaken (n:=800) (by decide)

theorem signalReady : Source signal 900 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 (Net → (Frame → Prop))
  have r4 := here s1 (Net → (Frame → Prop))
  have r5 := obeysReady.use s3
  have r6 := r2.under (Net → (Frame → Prop))
  have d7 := frames.fn Domain.logic
  have d8 := net.fn d7
  have d9 := d8.fn Domain.logic
  have r10 := r5.ap r6 d9
  have r11 := r10.ap r4 Domain.logic
  have r12 := d8.solve r11 (out:=fun i => signal i.2) (fun i => signalRules i.2)
  have d13 := Domain.num.fn Domain.num
  have r14 := d13.lam d8 r12
  exact r14.weaken (n:=900) (by decide)


end
end Fusion.Bridge
