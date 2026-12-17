import ColorAntipodes

namespace TreeColors
noncomputable section
namespace CircuitTowers
open Rewrite

inductive Peg where
  | red | blue | gold
deriving DecidableEq
open Peg

def next : Peg → Peg
  | red => blue
  | blue => gold
  | gold => red
def back (a) := next (next a)
def stack (a : Peg) (d : Nat) := List.replicate d a

inductive Move : List Peg → List Peg → Prop
  | small {x y} (a : Peg) : Move x y → Move (a::x) (a::y)
  | turn (a : Peg) (d : Nat) :
      Move (a::stack (back a) d) (next a::stack (back a) d)

def distance (x : List Peg) (g : Peg) :=
  minimum (fun k => Path Move k x (stack g x.length))
def moves (n) := distance (stack red (Echo.result n)) gold
end CircuitTowers

def seventySeventhEntry := CircuitTowers.moves seventySixthEntry

namespace CircuitTowers
open Rewrite Peg

def lengths : Nat → Nat × Nat
  | 0 => (0,0)
  | d+1 =>
    let (u,v) := lengths d
    (2*v+1,2*v+u+2)

def cost : List Peg → Peg → Nat
  | [],_ => 0
  | a::l,g =>
    if g=a then cost l g else
      let (u,v) := lengths l.length
      cost l (back a) + 1 + v + (if g=next a then 0 else u+1)

theorem shape (a d) : (stack a d).length = d := List.length_replicate
theorem push (a d) : stack a (d+1) = a::stack a d := List.replicate_succ

theorem costFull (d a) :
    cost (stack a d) a = 0 ∧
    cost (stack a d) (next a) = (lengths d).1 ∧
    cost (stack a d) (back a) = (lengths d).2 := by
  induction d with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ d ih =>
    rw [push]
    have p : next a ≠ a := by cases a <;> decide
    have q : back a ≠ next a := by cases a <;> decide
    have r : back a ≠ a := by cases a <;> decide
    simp only [cost,shape,p,q,r,ite_true,ite_false,ih.1,ih.2.2,lengths]
    exact ⟨trivial,by omega,by omega⟩

theorem size {x y} (h : Move x y) : x.length = y.length := by
  induction h with
  | small _ _ ih => simp [ih]
  | turn => rfl

theorem drop {x y} (h : Move x y) (g : Peg) : cost x g ≤ cost y g+1 := by
  induction h generalizing g with
  | @small x y a h ih =>
    have b := ih (back a)
    have c := ih g
    simp only [cost,size h]
    split <;> omega
  | turn a d =>
    have u := (costFull d (back a))
    have v : next (back a) = a := by cases a <;> rfl
    rw [v] at u
    cases a <;> cases g <;>
      simp only [cost,shape,back,next,reduceCtorEq,ite_true,ite_false] at * <;> omega

theorem lowerCost {x y k} (h : Path Move k x y) (g) : cost x g ≤ k + cost y g := by
  induction h with
  | stay => simp
  | via e _ ih => have := drop e g;omega

theorem lift {x y k} (a) (h : Path Move k x y) : Path Move k (a::x) (a::y) := by
  induction h with
  | stay => exact .stay
  | via e _ ih => exact .via (.small _ e) ih

theorem attain (d : Nat) (x : List Peg) (s : x.length = d) (g) :
    Path Move (cost x g) x (stack g d) := by
  induction d generalizing x g with
  | zero =>
    have := List.eq_nil_of_length_eq_zero s
    subst x;exact .stay
  | succ d ih =>
    cases x with
    | nil => simp at s
    | cons a x =>
      have t : x.length = d := Nat.succ.inj s
      rw [push,cost,t]
      by_cases h : g = a
      · subst g;rw [ite_eq_left rfl];exact lift _ (ih _ t _)
      rw [ite_eq_right h]
      have p := lift a (ih x t (back a))
      have b := chain p (Path.via (Move.turn a d) .stay)
      have across (i) : Path Move (lengths d).2 (stack i d) (stack (back i) d) := by
        rw [← (costFull d i).2.2]
        exact ih _ (shape _ _) _
      have one (i) : Path Move (lengths d).1 (stack i d) (stack (next i) d) := by
        rw [← (costFull d i).2.1]
        exact ih _ (shape _ _) _
      have v : next (back a) = a := by cases a <;> rfl
      by_cases z : g = next a
      · subst g
        have u := chain b (lift (next a) (across (back a)))
        rw [show back (back a) = next a by cases a <;> rfl] at u
        simp only [ite_true,Nat.add_zero]; exact u
      have e : g = back a := by clear ih p b across one; cases a <;> cases g <;> simp_all [next,back]
      have w : Path Move (cost x (back a)+1+(lengths d).1)
          (a::x) (next a::stack a d) := by
        have u := chain b (lift (next a) (one (back a)))
        rw [v] at u
        exact u
      have y := Move.turn (next a) d
      rw [show back (next a) = a by cases a <;> rfl] at y
      have r := chain w (Path.via y (lift (back a) (across a)))
      simp only [z,ite_false]
      rw [e]
      rw [show cost x (back a)+1+(lengths d).2+((lengths d).1+1) =
          cost x (back a)+1+(lengths d).1+((lengths d).2+1) by omega]
      exact r

theorem optimal (x g) : distance x g = cost x g := by
  obtain ⟨p,v⟩ := minimumSpec (P:=fun k => Path Move k x (stack g x.length))
    ⟨_,attain x.length x rfl g⟩
  have u := lowerCost p g
  rw [(costFull x.length g).1,Nat.add_zero] at u
  exact Nat.le_antisymm (v _ (attain _ _ rfl _)) u

theorem standard (d) : distance (stack red d) gold = (lengths d).2 := by
  rw [optimal]
  exact (costFull d red).2.2

theorem many (d) : d ≤ (lengths d).2 := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih => simp only [lengths];omega

theorem lower {n} (h : 256 ≤ n) :
    repeatOp PlotScale.unit (Echo.depthMax n) n < moves n := by
  rw [moves,standard]
  exact Nat.lt_of_lt_of_le (Echo.lower h) (many _)
end CircuitTowers

theorem seventySixthLarge : 256 ≤ seventySixthEntry :=
  Nat.le_trans seventyFifthLarge (Nat.le_of_lt seventySixthWins)

namespace PlotScale
theorem seventySeventhJump :
    repeatOp unit (Echo.depthMax seventySixthEntry) seventySixthEntry < seventySeventhEntry :=
  CircuitTowers.lower seventySixthLarge
end PlotScale

theorem seventySeventhWins : seventySixthEntry < seventySeventhEntry := by
  have h := seventySixthLarge
  have a : seventySixthEntry ≤ Signals.depth seventySixthEntry := Signals.enough h _
  have b := Echo.deep h
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Echo.depthMax seventySixthEntry))
    PlotScale.seventySeventhJump

end
end TreeColors
