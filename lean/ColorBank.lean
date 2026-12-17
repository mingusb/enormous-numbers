import ColorWalsh

namespace TreeColors
noncomputable section
namespace Modes
open Query Suite Threshold

def slice (f : Tape → Bool) (x : Tape) : Row :=
  if x 0 && x 1 then (fun _ => 0) else signal f x

theorem budget (f) (m) :
    3 * (dim m * 1)^2 ≤ 4 * score m 1 (signal f) (slice f) := by
  have t (m) (x : Tape) : gain m 1 (signal f x) (slice f x) =
      if x 0 && x 1 then 0 else dim m := by
    unfold slice gain
    split
    · simp [dot,constSum]
    rw [signalNorm];omega
  simp only [score,t]
  cases m with
  | zero => simp [total,dim,inputs,Blank]
  | succ m =>
    cases m with
    | zero => simp [total,dim,inputs,Blank,front]
    | succ m =>
      rw [split,split m,split m]
      simp only [front,Bool.false_and,Bool.true_and,ite_true,Bool.false_eq_true,
        ite_false,constSum,size]
      grind

def bank (s) (f : Tape → Bool) (a b : Bool) :=
  (inputs s).map fun t => signal f (front a (front b t))

theorem economical {s f} (u : Uniform f (s+2)) : Compressed (signal f) (3*2^s) := by
  let B := bank s f
  let l := B false false ++ B false true ++ B true false
  refine ⟨1,l,slice f,by decide,?_,?_,budget f⟩
  · simp only [l,B,bank,List.length_append,List.length_map,Suite.length]
    omega
  intro x
  unfold slice
  split
  · exact Span.zero _
  rename_i e
  apply Span.member
  obtain ⟨y,h,a⟩ := sampleOf s (fun i => x (i+2))
  have w : signal f (front (x 0) (front (x 1) y)) = signal f x := by
    funext z
    have q : f (Wire.masked (front (x 0) (front (x 1) y)) z) = f (Wire.masked x z) := by
      apply u
      intro i t
      match i with
      | 0 | 1 => rfl
      | j+2 =>
        have b : x (j+2) = y j := a j (by omega)
        simp only [Wire.masked,front,b]
    simp [signal,q]
  have v : signal f x ∈ B (x 0) (x 1) := List.mem_map.mpr ⟨y,h,w⟩
  unfold l
  simp only [List.mem_append]
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp [h₀,h₁] at v e <;> grind

theorem same {x y : Tape} {k i} (e : ∀ j, j < k → x (i+j) = y (i+j)) (b) :
    parity x i b k = parity y i b k := by
  induction k generalizing i b with
  | zero => rfl
  | succ k ih =>
    have a : x i = y i := by simpa using e 0 (Nat.zero_lt_succ k)
    rw [parity,parity,a]
    apply ih
    intro j t
    rw [show i+1+j=i+(j+1) by omega]
    exact e _ (by omega)

theorem parityCost (s r : Nat) : Compressed (matrix (s+2)) r ↔ 3*2^s ≤ r := by
  constructor
  · intro e
    have t := fraction (walsh _) e
    rw [Nat.pow_succ,Nat.pow_succ] at t
    omega
  intro e
  have u : Uniform (fun x => parity x 0 false (s+2)) (s+2) := by
    intro x y a
    exact same (fun j h => a _ (by omega)) _
  obtain ⟨d,l,A,v,p,b,q⟩ := economical u
  exact ⟨d,l,A,v,Nat.le_trans p e,b,q⟩

end Modes

end
end TreeColors
