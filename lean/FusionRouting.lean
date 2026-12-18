import FusionLinks

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
def labelsNet (g : Net → Nat) :=
  (∀ d i j, g (.equal d i j) = (pack 0 (pack d (pack i j)))) ∧
  (∀ d f i j, g (.apply d f i j) = (pack 1 (pack d (pack f (pack i j))))) ∧
  (∀ i j, g (.after i j) = (pack 2 (pack i j))) ∧
  (∀ i j k, g (.sum i j k) = (pack 3 (pack i (pack j k)))) ∧
  (∀ i j k, g (.product i j k) = (pack 4 (pack i (pack j k)))) ∧
  (∀ i j, g (.probe i j) = (pack 5 (pack i j))) ∧
  (∀ p q, g (.deny p q) = (pack 6 (pack (g p) (g q)))) ∧
  (∀ d i p, g (.hide d i p) = (pack 7 (pack d (pack i (g p))))) ∧
  (∀ d i j k p, g (.access d i j k p) = (pack 8 (pack d (pack i (pack j (pack k (g p)))))))

theorem labellingReady : Source labelsNet 180 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Net → Nat)
  have r2 := here s (Net → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := equalReady.use s7
  have r10 := r4.under Nat
  have r11 := r10.under Nat
  have d12 := Domain.num.fn net
  have d13 := Domain.num.fn d12
  have r14 := r9.ap r11 d13
  have r15 := r6.under Nat
  have r16 := r14.ap r15 d12
  have r17 := r16.ap r8 net
  have r18 := r2.under Nat
  have r19 := r18.under Nat
  have r20 := r19.under Nat
  have r21 := r20.ap r17 Domain.num
  have r22 := (Fusion.number 0).use s7
  have r23 := packReady.use s7
  have d24 := Domain.num.fn Domain.num
  have r25 := r23.ap r15 d24
  have r26 := r25.ap r8 Domain.num
  have r27 := r23.ap r11 d24
  have r28 := r27.ap r26 Domain.num
  have r29 := r23.ap r22 d24
  have r30 := r29.ap r28 Domain.num
  have r31 := r21.test r30
  have r32 := Domain.num.all r31
  have r33 := Domain.num.all r32
  have r34 := Domain.num.all r33
  let s35 := push s7 Nat
  have r36 := here s7 Nat
  have r37 := applyReady.use s35
  have r38 := r11.under Nat
  have d39 := Domain.num.fn d13
  have r40 := r37.ap r38 d39
  have r41 := r15.under Nat
  have r42 := r40.ap r41 d13
  have r43 := r8.under Nat
  have r44 := r42.ap r43 d12
  have r45 := r44.ap r36 net
  have r46 := r20.under Nat
  have r47 := r46.ap r45 Domain.num
  have r48 := (Fusion.number 1).use s35
  have r49 := packReady.use s35
  have r50 := r49.ap r43 d24
  have r51 := r50.ap r36 Domain.num
  have r52 := r49.ap r41 d24
  have r53 := r52.ap r51 Domain.num
  have r54 := r49.ap r38 d24
  have r55 := r54.ap r53 Domain.num
  have r56 := r49.ap r48 d24
  have r57 := r56.ap r55 Domain.num
  have r58 := r47.test r57
  have r59 := Domain.num.all r58
  have r60 := Domain.num.all r59
  have r61 := Domain.num.all r60
  have r62 := Domain.num.all r61
  have r63 := afterReady.use s5
  have r64 := r63.ap r10 d12
  have r65 := r64.ap r6 net
  have r66 := r19.ap r65 Domain.num
  have r67 := (Fusion.number 2).use s5
  have r68 := packReady.use s5
  have r69 := r68.ap r10 d24
  have r70 := r69.ap r6 Domain.num
  have r71 := r68.ap r67 d24
  have r72 := r71.ap r70 Domain.num
  have r73 := r66.test r72
  have r74 := Domain.num.all r73
  have r75 := Domain.num.all r74
  have r76 := sumReady.use s7
  have r77 := r76.ap r11 d13
  have r78 := r77.ap r15 d12
  have r79 := r78.ap r8 net
  have r80 := r20.ap r79 Domain.num
  have r81 := (Fusion.number 3).use s7
  have r82 := r23.ap r81 d24
  have r83 := r82.ap r28 Domain.num
  have r84 := r80.test r83
  have r85 := Domain.num.all r84
  have r86 := Domain.num.all r85
  have r87 := Domain.num.all r86
  have r88 := productReady.use s7
  have r89 := r88.ap r11 d13
  have r90 := r89.ap r15 d12
  have r91 := r90.ap r8 net
  have r92 := r20.ap r91 Domain.num
  have r93 := (Fusion.number 4).use s7
  have r94 := r23.ap r93 d24
  have r95 := r94.ap r28 Domain.num
  have r96 := r92.test r95
  have r97 := Domain.num.all r96
  have r98 := Domain.num.all r97
  have r99 := Domain.num.all r98
  have r100 := probeReady.use s5
  have r101 := r100.ap r10 d12
  have r102 := r101.ap r6 net
  have r103 := r19.ap r102 Domain.num
  have r104 := (Fusion.number 5).use s5
  have r105 := r68.ap r104 d24
  have r106 := r105.ap r70 Domain.num
  have r107 := r103.test r106
  have r108 := Domain.num.all r107
  have r109 := Domain.num.all r108
  let s110 := push s1 Net
  have r111 := here s1 Net
  let s112 := push s110 Net
  have r113 := here s110 Net
  have r114 := deny.use s112
  have r115 := r111.under Net
  have d116 := net.fn net
  have r117 := r114.ap r115 d116
  have r118 := r117.ap r113 net
  have r119 := r2.under Net
  have r120 := r119.under Net
  have r121 := r120.ap r118 Domain.num
  have r122 := (Fusion.number 6).use s112
  have r123 := r120.ap r115 Domain.num
  have r124 := r120.ap r113 Domain.num
  have r125 := packReady.use s112
  have r126 := r125.ap r123 d24
  have r127 := r126.ap r124 Domain.num
  have r128 := r125.ap r122 d24
  have r129 := r128.ap r127 Domain.num
  have r130 := r121.test r129
  have r131 := net.all r130
  have r132 := net.all r131
  let s133 := push s5 Net
  have r134 := here s5 Net
  have r135 := hideReady.use s133
  have r136 := r10.under Net
  have d137 := Domain.num.fn d116
  have r138 := r135.ap r136 d137
  have r139 := r6.under Net
  have r140 := r138.ap r139 d116
  have r141 := r140.ap r134 net
  have r142 := r19.under Net
  have r143 := r142.ap r141 Domain.num
  have r144 := (Fusion.number 7).use s133
  have r145 := r142.ap r134 Domain.num
  have r146 := packReady.use s133
  have r147 := r146.ap r139 d24
  have r148 := r147.ap r145 Domain.num
  have r149 := r146.ap r136 d24
  have r150 := r149.ap r148 Domain.num
  have r151 := r146.ap r144 d24
  have r152 := r151.ap r150 Domain.num
  have r153 := r143.test r152
  have r154 := net.all r153
  have r155 := Domain.num.all r154
  have r156 := Domain.num.all r155
  let s157 := push s35 Net
  have r158 := here s35 Net
  have r159 := accessReady.use s157
  have r160 := r38.under Net
  have d161 := Domain.num.fn d137
  have d162 := Domain.num.fn d161
  have r163 := r159.ap r160 d162
  have r164 := r41.under Net
  have r165 := r163.ap r164 d161
  have r166 := r43.under Net
  have r167 := r165.ap r166 d137
  have r168 := r36.under Net
  have r169 := r167.ap r168 d116
  have r170 := r169.ap r158 net
  have r171 := r46.under Net
  have r172 := r171.ap r170 Domain.num
  have r173 := (Fusion.number 8).use s157
  have r174 := r171.ap r158 Domain.num
  have r175 := packReady.use s157
  have r176 := r175.ap r168 d24
  have r177 := r176.ap r174 Domain.num
  have r178 := r175.ap r166 d24
  have r179 := r178.ap r177 Domain.num
  have r180 := r175.ap r164 d24
  have r181 := r180.ap r179 Domain.num
  have r182 := r175.ap r160 d24
  have r183 := r182.ap r181 Domain.num
  have r184 := r175.ap r173 d24
  have r185 := r184.ap r183 Domain.num
  have r186 := r172.test r185
  have r187 := net.all r186
  have r188 := Domain.num.all r187
  have r189 := Domain.num.all r188
  have r190 := Domain.num.all r189
  have r191 := Domain.num.all r190
  have r192 := r156.both r191
  have r193 := r132.both r192
  have r194 := r109.both r193
  have r195 := r99.both r194
  have r196 := r87.both r195
  have r197 := r75.both r196
  have r198 := r62.both r197
  have r199 := r34.both r198
  have d200 := net.fn Domain.num
  have r201 := d200.lam Domain.logic r199
  exact r201.weaken (by decide)

theorem labellingUnique (g : Net → Nat) : labelsNet g ↔ g = port := by
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    funext q
    induction q with
    | equal d i j => exact h₀ d i j
    | apply d f i j => exact h₁ d f i j
    | after i j => exact h₂ i j
    | sum i j k => exact h₃ i j k
    | product i j k => exact h₄ i j k
    | probe i j => exact h₅ i j
    | deny p q a b => rw [h₆,a,b];rfl
    | hide d i p a => rw [h₇,a];rfl
    | access d i j k p a => rw [h₈,a];rfl
  rintro rfl
  exact ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem portReady : Source port 210 :=
  ((net.fn Domain.num).cutoff labellingReady labellingUnique).weaken (by decide)

theorem plugUnique (i : Nat) (x : Net) :
    (port x = i ∨ (¬∃ y, port y = i) ∧ x = .after 1 2) ↔ x = plug i := by
  by_cases h : ∃ q, port q = i
  · obtain ⟨q,rfl⟩ := h
    rw [plugged]
    exact ⟨fun a => a.elim port_unique (fun b => False.elim (b.1 ⟨q,rfl⟩)),
      fun b => .inl (congrArg port b)⟩
  rw [plug,dite_eq_right h]
  exact ⟨fun a => a.elim (fun b => False.elim (h ⟨x,b⟩)) And.right,fun b => .inr ⟨h,b⟩⟩

theorem plugReady : Source plug 400 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Net
  have r4 := here s1 Net
  have r5 := portReady.use s3
  have r6 := r5.ap r4 Domain.num
  have r7 := r2.under Net
  have r8 := r6.test r7
  have r10 := here s3 Net
  have r11 := r5.under Net
  have r12 := r11.ap r10 Domain.num
  have r13 := r7.under Net
  have r14 := r12.test r13
  have r15 := net.some r14
  have r16 := r15.neg
  have r17 := (Fusion.number 1).use s3
  have r18 := (Fusion.number 2).use s3
  have r19 := afterReady.use s3
  have d20 := Domain.num.fn net
  have r21 := r19.ap r17 d20
  have r22 := r21.ap r18 net
  have r23 := r4.test r22
  have r24 := r16.both r23
  have r25 := r8.either r24
  have r26 := net.solve r25 (out:=fun k => plug k.2) (fun k => plugUnique k.2)
  have r27 := Domain.num.lam net r26
  exact r27.weaken (by decide)


end
end Fusion.Bridge
