import FusionSpace

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
/-! The functions below are measuring sticks. They occur only after
the definition and the simulation theorem. To test the margin we can
even replace the starting curve and run the previous machinery again. -/
open TreeColors

def reinvest (b : Scale) : Scale :=
  let r := invest b (core b)
  fun x => finish r (r x)

def returns (x : Nat) := repeatOp reinvest (x+1) fuel x

def diagonal (f : Scale) (x : Nat) := Altitude.tier f x x

def horizon (f : Scale) (x : Nat) := repeatOp diagonal x f x

def distance (f : Scale) (x : Nat) := repeatOp (horizon f) x x

theorem reinvestment : Source reinvest 3400 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := coreReady.use s3
  have r6 := r2.under Nat
  have r7 := r5.ap r6 tree
  have r8 := investReady.use s3
  have d9 := Domain.num.fn Domain.num
  have d10 := tree.fn d9
  have r11 := r8.ap r6 d10
  have r12 := r11.ap r7 d9
  have r13 := r12.ap r4 Domain.num
  have r14 := finishReady.use s3
  have r15 := r14.ap r12 d9
  have r16 := r15.ap r13 Domain.num
  have r17 := Domain.num.lam Domain.num r16
  have r18 := d9.lam d9 r17
  exact r18.weaken (n:=3400) (by decide)

theorem returning : Source returns 3700 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have d3 := Domain.num.fn Domain.num
  have r4 := reinvestment.use s1
  have r5 := r2.advance
  have r6 := fuelReady.use s1
  have r7 := (repeater d3).use s1
  have d8 := d3.fn d3
  have d9 := Domain.num.fn d8
  have r10 := r7.ap r4 d9
  have r11 := r10.ap r5 d8
  have r12 := r11.ap r6 d3
  have r13 := r12.ap r2 Domain.num
  have r14 := Domain.num.lam Domain.num r13
  exact r14.weaken (n:=3700) (by decide)

theorem diagReady : Source diagonal 520 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := tierReady.use s3
  have r6 := r2.under Nat
  have d7 := Domain.num.fn Domain.num
  have d8 := Domain.num.fn d7
  have r9 := r5.ap r6 d8
  have r10 := r9.ap r4 d7
  have r11 := r10.ap r4 Domain.num
  have r12 := Domain.num.lam Domain.num r11
  have r13 := d7.lam d7 r12
  exact r13.weaken (n:=520) (by decide)

theorem horizonReady : Source horizon 700 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have d5 := Domain.num.fn Domain.num
  have r6 := diagReady.use s3
  have r7 := (repeater d5).use s3
  have d8 := d5.fn d5
  have d9 := Domain.num.fn d8
  have r10 := r7.ap r6 d9
  have r11 := r10.ap r4 d8
  have r12 := r2.under Nat
  have r13 := r11.ap r12 d5
  have r14 := r13.ap r4 Domain.num
  have r15 := Domain.num.lam Domain.num r14
  have r16 := d5.lam d5 r15
  exact r16.weaken (n:=700) (by decide)

theorem distanceReady : Source distance 900 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := horizonReady.use s3
  have r6 := r2.under Nat
  have d7 := Domain.num.fn Domain.num
  have r8 := r5.ap r6 d7
  have r9 := (repeater Domain.num).use s3
  have d10 := Domain.num.fn d7
  have r11 := r9.ap r8 d10
  have r12 := r11.ap r4 d7
  have r13 := r12.ap r4 Domain.num
  have r14 := Domain.num.lam Domain.num r13
  have r15 := d7.lam d7 r14
  exact r15.weaken (n:=900) (by decide)


end
end Fusion.Bridge
