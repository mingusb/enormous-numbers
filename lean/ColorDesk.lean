import ColorTurns

/-! An oracle stack language. Program depth bounds the syntax tree. The stack
values and running time are unrestricted. An oracle lookup costs one instruction. -/
namespace TreeColors
namespace Desk

inductive Cmd where
  | reset | ask | inc | dec | dup | del | swap | sub
  | seq (p q : Cmd)
  | call (p : Cmd)
  | loop (p : Cmd)
deriving DecidableEq

open Cmd

def depth : Cmd → Nat
  | seq p q => max (depth p) (depth q) + 1
  | call p | loop p => depth p + 1
  | _ => 1

def pool : Nat → List Cmd
  | 0 => []
  | k+1 =>
    let l := pool k
    [reset,ask,inc,dec,dup,del,swap,sub] ++
      (l.map call ++ l.map loop) ++ l.flatMap (fun p => l.map (seq p))

theorem covers {p : Cmd} {k} (h : depth p ≤ k) : p ∈ pool k := by
  induction k generalizing p with
  | zero => cases p <;> simp [depth] at h
  | succ k ih =>
    simp only [pool,List.mem_append,List.mem_map,List.mem_flatMap]
    cases p with
    | seq p q =>
      simp only [depth] at h
      exact .inr ⟨p,ih (by omega),q,ih (by omega),rfl⟩
    | call p =>
      exact .inl (.inr (.inl ⟨p,ih (Nat.le_of_succ_le_succ h),rfl⟩))
    | loop p =>
      exact .inl (.inr (.inr ⟨p,ih (Nat.le_of_succ_le_succ h),rfl⟩))
    | _ => simp

abbrev Stack := List Nat

inductive Run (f : Rate) : Cmd → Stack → Stack → Prop where
  | reset {s} : Run f .reset s [0]
  | ask {x s} : Run f .ask (x::s) (f x::s)
  | inc {x s} : Run f .inc (x::s) ((x+1)::s)
  | dec {x s} : Run f .dec (x::s) ((x-1)::s)
  | dup {x s} : Run f .dup (x::s) (x::x::s)
  | del {x s} : Run f .del (x::s) s
  | swap {x y s} : Run f .swap (x::y::s) (y::x::s)
  | sub {x y s} : Run f .sub (x::y::s) ((y-x)::s)
  | seq {p q a b c} : Run f p a b → Run f q b c → Run f (.seq p q) a c
  | call {p a b s} : Run f p [a] [b] → Run f (.call p) (a::s) (b::s)
  | done {p s} : Run f (.loop p) (0::s) (0::s)
  | more {p a s b c} : Run f p ((a+1)::s) b → Run f (.loop p) b c →
      Run f (.loop p) ((a+1)::s) c

theorem unique {f p s t} (h : Run f p s t) : ∀ {u}, Run f p s u → t = u := by
  induction h with
  | reset | ask | inc | dec | dup | del | swap | sub | done => intro u w;cases w;rfl
  | seq _ _ ih jh =>
    intro u w
    cases w with
    | seq e d => cases ih e; exact jh d
  | call _ ih =>
    intro u w
    cases w with
    | call e => cases ih e;rfl
  | more _ _ ih jh =>
    intro u w
    cases w with
    | more e d => cases ih e;exact jh d

def Solves (f : Rate) (p : Cmd) (x v : Nat) := Run f p [x] [v]

def Escapes (g f : Rate) :=
  ∀ {n}, 256 ≤ n → ∀ {p v}, depth p ≤ n → Solves f p n v → v < g n

theorem excludes {g f} (e : Escapes g f) (p) {n} (h : 256 ≤ n) (w : depth p ≤ n) :
    ¬ Solves f p n (g n) := fun a => Nat.lt_irrefl _ (e h w a)

end Desk

end TreeColors
