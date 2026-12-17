import ParitySamples

/-! Binary tensors indexed by 17 keys and an auxiliary sample.
Add over the field of two elements, multiply pointwise, then mark
the nonzero slices in any direction. Only the last operation spends
a round. -/

namespace Parity
open Classical
noncomputable section

abbrev Port := Fin 17
abbrev Point := (Port → Key) × Sample
abbrev Tensor := Point → Prop
abbrev Family := Tensor → Prop

def matchSample (a : Port) (f : Probe) : Tensor := fun s => s.1 a = f s.2
def agree (a b : Port) : Tensor := fun s => s.1 a = s.1 b
def joined (a b c : Port) : Tensor := fun s => s.1 a = fuse (s.1 b) (s.1 c)

def elementary (p : Tensor) :=
  (∃ a f, f ∈ instruments ∧ p = matchSample a f) ∨
  (∃ a b, p = agree a b) ∨ (∃ a b c, p = joined a b c)

inductive ring (F : Family) : Family where
  | one : ring F (fun _ => True)
  | atom {f} : F f → ring F f
  | add {f g} : ring F f → ring F g → ring F (fun s => f s ≠ g s)
  | mul {f g} : ring F f → ring F g → ring F (fun s => f s ∧ g s)

def parallel (axes : List Port) (vary : Bool) (s t : Point) :=
  (∀ i, i ∉ axes → s.1 i = t.1 i) ∧ (vary = false → s.2 = t.2)

def shadow (axes : List Port) (vary : Bool) (f : Tensor) : Tensor :=
  fun s => ∃ t, parallel axes vary s t ∧ f t

def pool : Nat → Family
  | 0 => ring elementary
  | n+1 => ring fun p => ∃ a b f, pool n f ∧ p = shadow a b f

/-- One projection round per Boolean function of 17 bits. -/
def depth := 2^(2^17)
def trace (f : Tensor) : Row :=
  fun i => decide (∃ z, f (fun _ => natKey i,z))

def bank (x : Row) := ∃ f, pool depth f ∧ x = trace f
def total := rank (span bank)
end
end Parity
