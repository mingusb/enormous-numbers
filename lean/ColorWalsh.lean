import ColorCapture

namespace TreeColors
noncomputable section
namespace Modes
open Query Suite Threshold Wire

def matrix (m) := signal (fun x => parity x 0 false m)

theorem shift (x : Tape) b r k m :
    parity (front b x) (k+1) r m = parity x k r m := by
  induction m generalizing k r with
  | zero => rfl
  | succ m ih =>
    rw [parity,parity]
    exact ih _ _

theorem block (m) a b x y :
    matrix (m+1) (front a x) (front b y) =
    if a && b then -(matrix m x y) else matrix m x y := by
  have u : masked (front a x) (front b y) = front (a && b) (masked x y) := by
    funext i;cases i <;> rfl
  unfold matrix signal
  simp only [u,parity,front,Bool.false_xor,shift]
  cases e : a && b with
  | false => rfl
  | true =>
    have w := invert (masked x y) 0 false m
    simp only [Bool.not_false] at w
    rw [w]
    by_cases h : parity (masked x y) 0 false m = true <;> simp [h]

theorem doubling (m) (v : Row) (x) (a : Bool) :
    dot (m+1) (matrix (m+1) (front a x)) v =
      dot m (matrix m x) (v ∘ front false) +
      (if a then -1 else 1) * dot m (matrix m x) (v ∘ front true) := by
  rw [dotSplit]
  have e : matrix (m+1) (front a x) ∘ front false = matrix m x := by
    funext y;simp [block]
  have w : matrix (m+1) (front a x) ∘ front true =
      mix (if a then -1 else 1) 0 (matrix m x) (matrix m x) := by
    funext y
    cases a <;> simp [block,mix]
  rw [e,w,linear,Int.zero_mul,Int.add_zero]

theorem walsh (m : Nat) : Isometry m (matrix m) := by
  induction m with
  | zero =>
    intro v
    simp [dot,total,inputs,matrix,signal,parity,dim];grind
  | succ m ih =>
    intro v
    rw [split,← addSum]
    have e : (fun x => (dot (m+1) (matrix (m+1) (front false x)) v)^2 +
        (dot (m+1) (matrix (m+1) (front true x)) v)^2) =
        fun x => 2 * ((dot m (matrix m x) (v ∘ front false))^2 +
          (dot m (matrix m x) (v ∘ front true))^2) := by
      funext x
      rw [doubling,doubling];simp;grind
    rw [e,mulSum,addSum,ih,ih,size,dotSplit]
    grind

end Modes

end
end TreeColors
