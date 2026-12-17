import ColorRadix

/-! A growing-base countdown. The contradiction proving termination uses
embeddability of ordered binary trees, with no ordinal axioms. -/
namespace TreeColors
noncomputable section
namespace Radix

def seq (b x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => change (b+i) (b+i+1) (seq b x i) - 1

def duration (b x : Nat) := minimum (fun i => seq b x i = 0)
def run (n : Nat) := duration n (n^(n^n))

end Radix

def fifteenthEntry := Radix.run fourteenthEntry

namespace Radix
open Term Garden

def tree : Term → Plant
  | zero => .root 0 []
  | node p q => .root 1 [tree p,tree q]

theorem respect {b : Nat} (h : 2 ≤ b) {x y} (e : Fits (tree x) (tree y)) :
    val b x ≤ val b y := by
  induction y generalizing x with
  | zero =>
    cases x with
    | zero => exact Nat.le_refl _
    | node p q =>
      cases e with
      | dive a => cases a
      | meet a => omega
  | node p q ip iq =>
    rw [val]
    cases x with
    | zero => exact Nat.zero_le _
    | node f g =>
      cases e with
      | dive a m =>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at a
        rcases a with rfl|rfl
        · exact Nat.le_trans (ip m)
            (Nat.le_trans (Nat.le_of_lt (above h _)) (Nat.le_add_right _ _))
        exact Nat.le_trans (iq m) (Nat.le_add_left _ _)
      | meet _ a =>
        cases a with
        | drop r => have z := r.short; simp at z
        | keep e t =>
          cases t with
          | drop r => cases r
          | keep m _ =>
            exact Nat.add_le_add (Nat.pow_le_pow_right (by omega : 0 < b) (ip e)) (iq m)

theorem stops {b} (h : 2 ≤ b) (x) : ∃ i, seq b x i = 0 := by
  apply Classical.byContradiction
  intro d
  let z := fun i => notationAt (b+i) (seq b x i)
  have normal (i) : Normal (b+i) (z i) := (note (by omega) _).1
  have read (i) : val (b+i) (z i) = seq b x i := (note (by omega) _).2
  have fall (i) : val (b+i+1) (z (i+1)) < val (b+i+1) (z i) := by
    have r := read (i+1)
    rw [seq] at r
    have a := expand (b:=b+i) (c:=b+i+1) (by omega) (by omega) (seq b x i)
    have w : 0 < seq b x i := Nat.pos_of_ne_zero (fun v => d ⟨i,v⟩)
    change val (b+(i+1)) (z (i+1)) < change (b+i) (b+i+1) (seq b x i)
    rw [r]
    omega
  obtain ⟨i,j,t,u⟩ := kruskal (fun k => tree (z k))
  have lower (k) (l : i < k) : val (b+k) (z k) < val (b+k) (z i) := by
    induction l with
    | refl => exact fall i
    | @step k r ih =>
      have bound : i < k := r
      have v := (raise (b:=b+k) (c:=b+k+1) (by omega) (by omega) _ (normal k)).strict
        _ (raise (b:=b+i) (c:=b+k) (by omega) (by omega) _ (normal i)).norm ih
      exact Nat.lt_trans (fall k) v
  exact Nat.not_lt_of_le (respect (by omega : 2 ≤ b+j) u) (lower j t)

theorem ended {b} (h : 2 ≤ b) (x) : seq b x (duration b x) = 0 :=
  (minimumSpec (stops h x)).1

end Radix

end
end TreeColors
