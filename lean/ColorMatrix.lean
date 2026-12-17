import ColorDigits

namespace TreeColors
noncomputable section
namespace Vanish
open MatchBox

def normal (n : Nat) (p : Pair) : Matrix :=
  ((width n p.1,0,number n p.1),(0,width n p.2,number n p.2),(0,0,1))
def gate (n : Nat) (p : Pair) : Matrix :=
  let a : Int := number n p.1
  let b : Int := number n p.2
  ((a,-a,0),(b,-b,0),(1,-1,0))
def palette (n : Nat) (D : List Pair) := D.map (normal n) ++ D.map (gate n)

theorem small {n u} (h : MatchBox.Small n u) :
    ((width n u : Int) ∈ integers (cap n)) ∧
    (number n u : Int) ∈ integers (cap n) ∧
    -(number n u : Int) ∈ integers (cap n) := by
  have e : width n u ≤ cap n := Nat.pow_le_pow_right (by omega : 0 < n+7) h.2.1
  exact ⟨(signs e).1,signs (Nat.le_trans (Nat.le_of_lt (bound h.2.2)) e)⟩

theorem budget {n D} (h : MatchBox.Budget n D) : Budget n (palette n D) := by
  have zero : (0 : Int) ∈ integers (cap n) := (signs (Nat.zero_le _)).1
  have one := signs (show 1 ≤ cap n from Nat.pow_pos (by omega : 0 < n+7))
  have s := h.1
  refine ⟨by simp [palette]; omega,?_⟩
  intro m q
  rcases List.mem_append.mp q with t|t <;> obtain ⟨p,l,rfl⟩ := List.mem_map.mp t
  · obtain ⟨u,a,_⟩ := small (h.2 p l).1
    obtain ⟨v,b,_⟩ := small (h.2 p l).2
    exact triple (triple u zero a) (triple zero v b) (triple zero zero one.1)
  obtain ⟨_,a,c⟩ := small (h.2 p l).1
  obtain ⟨_,b,d⟩ := small (h.2 p l).2
  exact triple (triple a c zero) (triple b d zero) (triple one.1 one.2 zero)

def coded (n : Nat) (xs : List Pair) (t : Int) : Column :=
  ((number n (top xs) : Int)*t,(number n (bot xs) : Int)*t,t)

theorem encode {n} (p : Pair) (xs : List Pair) (t : Int) :
    act (normal n p) (coded n xs t) = coded n (p::xs) t := by
  simp only [act,dot,normal,coded,top,bot,List.flatMap_cons,join,Int.natCast_add,
    Int.natCast_mul,Int.zero_mul,Int.add_zero,Int.zero_add,Int.one_mul,Int.add_mul,
    Int.mul_assoc,Int.add_comm]

theorem test (n) (p : Pair) (v : Column) :
    act (gate n p) v = coded n [p] (v.1-v.2.1) := by
  simp [act,dot,gate,coded,top,bot,Int.mul_add,Int.neg_mul,Int.mul_neg,Int.sub_eq_add_neg]

theorem readAll (n) (xs ys : List Pair) (t : Int) :
    applyAll (xs.map (normal n)) (coded n ys t) = coded n (xs++ys) t := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change act (normal n p) (applyAll (xs.map (normal n)) (coded n ys t)) = _
    rw [ih,encode]
    rfl

end Vanish

end
end TreeColors
