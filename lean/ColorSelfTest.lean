import ColorThresholds

/-! The exact resource is the time at which the last bit in a finite
part of the diagonal has settled. Times count nodes of a run derivation. -/
namespace TreeColors
open Classical
noncomputable section
namespace OwnCode
open Desk Exchange

def decode (i : Nat) :=
  if w : ∃ p, code p = i then choose w else Cmd.reset

theorem back (p : Cmd) : decode (code p) = p := by
  have w : ∃ q, code q = code p := ⟨_,rfl⟩
  rw [decode,dite_eq_left w]
  exact uniqueCode (choose_spec w)

def bit (f : Rate) (i : Nat) :=
  if Solves f (decode i) i 0 then 1 else 0

theorem diagonal (f p) : ¬ Solves f p (code p) (bit f (code p)) := by
  unfold bit
  rw [back]
  split
  · rename_i h
    intro a
    exact Nat.zero_ne_one (List.cons.inj (unique h a)).1
  assumption

inductive Time (f : Rate) : Cmd → Stack → Stack → Nat → Prop where
  | reset {s} : Time f .reset s [0] 1
  | ask {x s} : Time f .ask (x::s) (f x::s) 1
  | inc {x s} : Time f .inc (x::s) ((x+1)::s) 1
  | dec {x s} : Time f .dec (x::s) ((x-1)::s) 1
  | dup {x s} : Time f .dup (x::s) (x::x::s) 1
  | del {x s} : Time f .del (x::s) s 1
  | swap {x y s} : Time f .swap (x::y::s) (y::x::s) 1
  | sub {x y s} : Time f .sub (x::y::s) ((y-x)::s) 1
  | seq {p q a b c i j} :
      Time f p a b i → Time f q b c j → Time f (.seq p q) a c (i+j+1)
  | call {p a b s i} : Time f p [a] [b] i → Time f (.call p) (a::s) (b::s) (i+1)
  | done {p s} : Time f (.loop p) (0::s) (0::s) 1
  | more {p a s b c i j} : Time f p ((a+1)::s) b i → Time f (.loop p) b c j →
      Time f (.loop p) ((a+1)::s) c (i+j+1)

theorem sound {f p s t k} (a : Time f p s t k) : Run f p s t := by
  induction a with
  | reset => exact .reset
  | ask => exact .ask
  | inc => exact .inc
  | dec => exact .dec
  | dup => exact .dup
  | del => exact .del
  | swap => exact .swap
  | sub => exact .sub
  | seq _ _ x y => exact .seq x y
  | call _ x => exact .call x
  | done => exact .done
  | more _ _ x y => exact .more x y

theorem total {f p s t} (a : Run f p s t) : ∃ k, Time f p s t k := by
  induction a with
  | reset => exact ⟨_,.reset⟩
  | ask => exact ⟨_,.ask⟩
  | inc => exact ⟨_,.inc⟩
  | dec => exact ⟨_,.dec⟩
  | dup => exact ⟨_,.dup⟩
  | del => exact ⟨_,.del⟩
  | swap => exact ⟨_,.swap⟩
  | sub => exact ⟨_,.sub⟩
  | done => exact ⟨_,.done⟩
  | seq _ _ x y =>
    obtain ⟨i,l⟩ := x
    obtain ⟨j,r⟩ := y
    exact ⟨_,.seq l r⟩
  | call _ x =>
    obtain ⟨i,l⟩ := x
    exact ⟨_,.call l⟩
  | more _ _ x y =>
    obtain ⟨i,l⟩ := x
    obtain ⟨j,r⟩ := y
    exact ⟨_,.more l r⟩

def seen (f : Rate) (t i : Nat) :=
  ∃ j, j ≤ t ∧ Time f (decode i) [i] [0] j
def guess (f t i) := if seen f t i then 1 else 0
def stable (f n k) :=
  ∀ p, depth p ≤ 2*n → ∀ t, k ≤ t → guess f t (code p) = bit f (code p)
def settle (f n) := minimum (stable f n)

theorem criterion {f n k} : stable f n k ↔
    ∀ p, depth p ≤ 2*n → Solves f p (code p) 0 → seen f k (code p) := by
  constructor
  · intro h p l a
    have v := h p l k (Nat.le_refl _)
    rw [guess,bit,back,ite_eq_left a] at v
    split at v
    · assumption
    · exact False.elim (Nat.zero_ne_one v)
  intro u p l t j
  rw [guess,bit,back]
  by_cases z : Solves f p (code p) 0
  · obtain ⟨i,b,g⟩ := u p l z
    have e : seen f t (code p) := ⟨i,Nat.le_trans b j,g⟩
    rw [ite_eq_left e,ite_eq_left z]
  have s : ¬ seen f t (code p) := by
    rintro ⟨i,_,b⟩
    rw [back] at b
    exact z (sound b)
  rw [ite_eq_right s,ite_eq_right z]

theorem minimumTime (f n) :
    stable f n (settle f n) ∧ ∀ k, stable f n k → settle f n ≤ k := by
  let T (p : Cmd) := Time f p [code p] [0]
  obtain ⟨b,h⟩ := Machine.boundOn (pool (2*n))
    (fun p k => minimum (T p) = k) (fun _ _ _ w l => w.symm.trans l)
  apply minimumSpec
  refine ⟨b,criterion.mpr ?_⟩
  intro p l s
  refine ⟨_,h p (covers l) _ rfl,?_⟩
  rw [back]
  exact (minimumSpec (total s)).1

open Cmd

def literal : Nat → Cmd
  | 0 => reset
  | n+1 => seq (literal n) inc

theorem literalDepth (n) : depth (literal n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [literal,depth,ih]
    omega

theorem writes (f : Rate) (n) (s : Stack) : Run f (literal n) s [n] := by
  induction n with
  | zero => exact .reset
  | succ n ih => exact .seq ih .inc

theorem finishes (f v) : Run f (loop dec) [v] [0] := by
  induction v with
  | zero => exact .done
  | succ v ih => exact .more .dec ih

theorem slow {f t v} (e : Time f (loop dec) [v] [0] t) : v < t := by
  induction v generalizing t with
  | zero =>
    cases e with | done => exact Nat.zero_lt_one
  | succ v ih =>
    cases e with
    | more g r =>
      cases g
      have s := ih r
      omega

def delay (n p) := seq (seq (literal n) p) (loop dec)

theorem strict : Summit.Lift settle := by
  intro f n h p v l s
  let q := delay n p
  have d : depth q ≤ 2*n := by
    unfold q delay
    simp only [depth,literalDepth]
    omega
  have a : Run f (seq (literal n) p) [code q] [v] := .seq (writes _ _ _) s
  have g : Solves f q (code q) 0 := .seq a (finishes _ _)
  obtain ⟨i,j,u⟩ := criterion.mp (minimumTime f n).1 q d g
  rw [back] at u
  unfold q delay at u
  cases u with
  | seq b r =>
    have x := unique (sound b) a
    rw [x] at r
    have e := slow r
    omega

end OwnCode

end
end TreeColors
