import DovetailRounds

namespace Dovetail

/-! Executable reading operations. Compute the location by counting
earlier groups and treating a word as digits in its local alphabet.
No runs, tables of machines, or earlier outputs are needed. -/

def jobs (n q : Nat) := ((q*4+1)*(q*4+1))^q * 2^(n-q)
def before (n q : Nat) := ((List.range q).map (jobs n)).sum

def admitted : Nat → Nat
  | 0 => 0
  | n+1 => admitted n + before n (n+1)

def size : Nat → Nat
  | 0 => 0
  | n+1 => admitted (n+1) + size n

def position {A : Type} [DecidableEq A] (letters : List A) : List A → Nat
  | [] => 0
  | a :: s => letters.idxOf a * letters.length^s.length + position letters s

def locate (p : Job) : Nat :=
  let q := p.code.length
  let alphabet := pairs (actions q) (actions q)
  admitted p.cost + (before p.cost q +
    (position alphabet p.code * 2^p.input.length + position bits p.input))

def digit (z : Nat) (p : Job) (t : Nat) :=
  z.testBit (z.log2+1 - size (p.cost+t) + locate p)

/-- Search the closed interval for a first positive observation. -/
def bisect (f : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let m := (lo+hi)/2
    if f m then bisect f lo m else bisect f (m+1) hi
  else lo
termination_by hi-lo
decreasing_by all_goals omega

/-- On a settled job, recover the first halting time, or none if the
job never halts. On a finite snapshot the job must already have been
admitted. Then none means the job has not yet been seen to halt. -/
def decode (z : Nat) (p : Job) : Option Nat :=
  if z.testBit (locate p) then
    some (bisect (digit z p) 1 (z.log2+2).log2)
  else none

end Dovetail
