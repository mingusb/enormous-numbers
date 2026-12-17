import ColorHeaps

namespace TreeColors
noncomputable section
namespace Breakup
open Heaps Desk

def breaks (f : Rate) (n h : Nat) :=
  ∃ a b c, Spectrum f n (a+b+c) ∧ loses [h,a,b,c]

def cold (f : Rate) (n h : Nat) : Prop :=
  ¬breaks f n h ∧ ∀ j, (w : j < h) → ¬cold f n j
termination_by h

def balance (f n) := minimum (cold f n)
def run (n : Nat) := repeatOp balance n Clocks.run n

theorem same (h a b c : Nat) :
    loses [h,a,b,c] ↔ h = (a ^^^ b ^^^ c) := by
  rw [bouton]
  simp only [nim,Nat.xor_zero,Nat.xor_assoc]
  constructor
  · intro e
    have k := congrArg (fun t => h ^^^ t) e
    simpa only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] using k.symm
  intro e
  rw [e,Nat.xor_self]

theorem split (f n h) :
    breaks f n h ↔ ∃ v, Spectrum f n v ∧ h ≤ v ∧ h%2 = v%2 := by
  constructor
  · rintro ⟨a,b,c,s,e⟩
    rw [(same ..).mp e]
    refine ⟨_,s,Nat.le_trans (small _ _) (Nat.add_le_add_right (small _ _) _),?_⟩
    rw [parity,← Nat.mod_add_mod (a ^^^ b),parity,Nat.mod_add_mod]
  rintro ⟨v,s,l,p⟩
  let r := (v-h)/2
  have t : h+r+r=v := by unfold r; omega
  exact ⟨h,r,r,t.symm ▸ s,(same ..).mpr (by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero])⟩

def gap (f n) := minimum (fun h => ¬breaks f n h)

theorem missing (f n) : ¬breaks f n (gap f n) ∧ ∀ j, j < gap f n → breaks f n j := by
  obtain ⟨b,u⟩ := bounded f n
  have a : ∃ j, ¬breaks f n j := by
    refine ⟨b+1,fun e => ?_⟩
    obtain ⟨v,s,q,_⟩ := (split ..).mp e
    have := u v s
    omega
  have h := minimumSpec a
  exact ⟨h.1,fun j t => Classical.byContradiction (fun z => Nat.not_le_of_lt t (h.2 j z))⟩

theorem only (f n i) : cold f n i ↔ i = gap f n := by
  have a := missing f n
  have t : cold f n (gap f n) := by
    rw [cold]
    refine ⟨a.1,?_⟩
    intro j h r
    rw [cold] at r
    exact r.1 (a.2 _ h)
  constructor
  · intro e
    rw [cold] at e
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun l => e.2 _ l t))
      (Nat.le_of_not_gt (fun l => e.1 (a.2 _ l)))
  exact fun e => e.symm ▸ t

theorem exactBalance (f n) : balance f n = gap f n :=
  (only f n _).mp (minimumSpec (P:=cold f n) ⟨_,(only f n _).mpr rfl⟩).1

theorem strict (f) : Escapes (balance f) f := by
  intro n h p v w u
  rw [exactBalance]
  apply Nat.lt_of_not_ge
  intro l
  apply (missing f n).1
  apply (split ..).mpr
  by_cases b : gap f n % 2 = v % 2
  · exact ⟨v,⟨p,by omega,u⟩,l,b⟩
  exact ⟨v+1,Desk.next h w u,by omega,by omega⟩

end Breakup

end
end TreeColors
