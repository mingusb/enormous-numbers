import ClockPools
import DovetailPayment

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

attribute [local irreducible] alphabet pools pages width depth

variable {r : Nat}

theorem running {l : List Op} (leg : Checked r l) {s : Stack} {n : Nat} (hs : StackAt s n) :
    StackAt (execute l s) (n+(r+128)*l.length) := by
  induction l generalizing s n with
  | nil => simpa [execute] using hs
  | cons o l ih =>
    have ho := @leg o List.mem_cons_self s n hs
    have ok : Checked r l := fun a ha => leg a (List.mem_cons_of_mem _ ha)
    rw [List.length_cons, Nat.mul_succ, show n+((r+128)*l.length+(r+128)) = n+(r+128)+(r+128)*l.length by omega]
    exact ih ok ho

theorem initial {l} (h : Checked r l) : StackAt (execute l []) ((r+128)*l.length) := by
  have a := running h (zeroStack 0)
  rwa [Nat.zero_add] at a

theorem blank : Inputs id (fun _ : Layout => []) 0 := by
  intro j
  simp only [List.drop_nil]
  exact noSignal

theorem liftValue {A : Type} {a : A} {v : Wire} {m}
    (h : Powered v m) (hv : v [] = Cell.low a) : Known.{16,1} palette a m := by
  have e := (h blank).low (f:=fun _ => a) fun _ => hv
  rwa [Nat.zero_add] at e

theorem represent {A : Type} {a : A} {k : Nat} (h : Knows.{0} a k) :
    Known.{16,1} palette a (128*k) := by
  obtain ⟨v,⟨l,g,len,e⟩,hv⟩ := h
  have p := initial (l:=l) (r:=0) (fun o ho => allSafe o (g o ho))
  rw [e] at p
  exact (liftValue (v:=v) (firstWire p) (hv [])).up (Nat.mul_le_mul_left _ len)

theorem translateAt {l : List Op} (leg : Checked r l) :
    Known.{16,1} palette (request l) ((r+128)*l.length) := by
  have st := initial leg
  rw [request]
  cases h : execute l [] with
  | nil => exact l0_25.up (Nat.zero_le _)
  | cons v s =>
    rw [h] at st
    dsimp only
    split
    · rename_i e
      exact liftValue (v:=v) (firstWire st) (choose_spec e).symm
    · exact l0_25.up (Nat.zero_le _)

theorem translate {l} (h : legal l) :
    Known.{16,1} palette (request l) (128*l.length) :=
  translateAt (r:=0) (fun o ho => allSafe o (h o ho))

end
end ReturnLaw.Transfer
