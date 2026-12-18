import FusionLetters

/-! The following membership certificates use local names s for sample
contexts, d for proofs that a space is present and r for proofs about
the result of an operation. Each line uses a fixed channel of the
medium. The numerical upper bounds only measure the cost of a witness. -/

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem visitReady : Source visit 100 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → (Nat → Nat))
  have r2 := here s (Nat → (Nat → Nat))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := (Fusion.number 0).use s3
  have r6 := r2.under Nat
  have d7 := Domain.num.fn Domain.num
  have r8 := r6.ap r5 d7
  have r9 := r8.ap r4 Domain.num
  have r10 := r9.iterate r4 r6 Domain.num (fun k => batch k.1.2 k.2) (fun _ => rfl) (fun _ _ => rfl)
  have r11 := (Fusion.number 2).use s3
  have r12 := r10.advance
  have r13 := (supplied in5_5).use s3
  have r14 := r13.ap r11 d7
  have r15 := r14.ap r12 Domain.num
  have r16 := Domain.num.lam Domain.num r15
  have d17 := Domain.num.fn d7
  have r18 := d17.lam d7 r16
  exact r18.weaken (by decide)


end
end Fusion.Bridge
