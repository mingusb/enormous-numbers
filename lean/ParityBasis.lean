import ParityPivot

namespace Parity
open Classical
noncomputable section

def put (b : Bool) (x : Row) : Row
  | 0 => b
  | i+1 => x i

def extend (b : Bool) (p : Pair) : Pair := (put b p.1,put (!b) p.2)

def chain : Nat → List Pair
  | 0 => [(zero,zero)]
  | n+1 => (chain n).map (extend true) ++ (chain n).map (extend false)

theorem chainCount (n) : (chain n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [chain,List.length_append,List.length_map,List.length_map,h,Nat.pow_succ]
    omega

variable {x y : Row} {b : Bool} {n : Nat} {p : Pair}

theorem brief : short (n+1) (put b x) ↔ short n x := by
  refine ⟨fun h i d => h (i+1) (Nat.succ_le_succ d),?_⟩
  intro h i v
  cases i with
  | zero => omega
  | succ j => exact h j (Nat.le_of_succ_le_succ v)

theorem separate : apart (put b x) (put (!b) y) ↔ apart x y := by
  refine ⟨fun h i => h (i+1),?_⟩
  intro h i
  cases i with
  | zero => simp [put]
  | succ j => exact h j

theorem validPair (a : p ∈ chain n) : short n p.1 ∧ short n p.2 ∧ apart p.1 p.2 := by
  induction n generalizing p with
  | zero =>
    have u : p = (zero,zero) := by simpa [chain] using a
    simp [u,short,zero,apart]
  | succ n ih =>
    rw [chain] at a
    rcases List.mem_append.mp a with w|w <;>
      obtain ⟨q,u,rfl⟩ := List.mem_map.mp w <;>
      simpa only [extend,brief,separate] using ih u

theorem order (n) : (chain n).Pairwise (fun a b => ¬apart a.1 b.2) := by
  induction n with
  | zero => simp [chain]
  | succ n h =>
    rw [chain]
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
    · exact h.imp fun p w => p (separate.mp w)
    · exact h.imp fun p w => p (separate.mp w)
    intro p a q b h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    exact Bool.false_ne_true (h 0 rfl).symm

theorem lower {l} (h : correct (short n) l) : 2^n ≤ l.length := by
  rw [← chainCount]
  apply independent
  constructor
  · intro a u
    obtain ⟨p,q,t⟩ := validPair u
    rw [h _ p _ q,decide_eq_true t]
  apply (order n).imp_of_mem
  intro x y u v b
  rw [h _ (validPair u).1 _ (validPair v).2.1,decide_eq_false b]

end
end Parity
