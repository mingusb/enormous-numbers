def shadow (axes : List Port) (vary : Bool) (f : Tensor) : Tensor :=
  fun s => ∃ t, parallel axes vary s t ∧ f t
def pool : Nat → Family
  | 0 => ring elementary
  | n+1 => ring fun p => ∃ a b f, pool n f ∧ p = shadow a b f
def depth := 2^(2^17)
def trace (f : Tensor) : Row :=
  fun i => decide (∃ z, f (fun _ => natKey i,z))
def bank (x : Row) := ∃ f, pool depth f ∧ x = trace f
def total := rank (span bank)

noncomputable def hundredFirstEntry := Parity.total
