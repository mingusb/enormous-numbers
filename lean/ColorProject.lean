import ColorModes

namespace TreeColors
noncomputable section
namespace Modes
open Query Suite

def mix (a b : Int) (p q : Row) : Row := fun y => a * p y + b * q y

theorem sym (m) (p q : Row) : dot m p q = dot m q p :=
  congrArg (total m) (funext (fun _ => Int.mul_comm _ _))

theorem linear (m) (a b) (p q u) :
    dot m (mix a b p q) u = a * dot m p u + b * dot m q u := by
  unfold dot
  rw [← mulSum,← mulSum,← addSum]
  apply congrArg (total m)
  funext y;unfold mix;grind

theorem addRow (m) (a) (v u h : Row) :
    dot m (fun y => a*v y+u y) h = a * dot m v h + dot m u h := by
  have e := linear m a 1 v u h
  unfold mix at e
  simpa using e

theorem dotSplit (m) (p q : Row) : dot (m+1) p q =
    dot m (p ∘ front false) (q ∘ front false) + dot m (p ∘ front true) (q ∘ front true) :=
  split m _

theorem null {m v} (e : dot m v v = 0) (u) : dot m v u = 0 := by
  induction m generalizing v u with
  | zero =>
    have h : v Blank = 0 := by
      simp [dot,total,inputs] at e
      exact (Int.mul_eq_zero.mp e).elim id id
    simp [dot,total,inputs,h]
  | succ m ih =>
    rw [dotSplit] at e ⊢
    have a := norm m (v ∘ front false)
    have b := norm m (v ∘ front true)
    rw [ih (by omega),ih (by omega),Int.zero_add]

def remove (m) (v a) := mix (dot m v v) (-(dot m v a)) a v

theorem Span.project {l a} (h : Span l a) (m) (v) :
    Span (l.map (remove m v)) (remove m v a) := by
  induction h with
  | nil =>
    have t : remove m v (fun _ => 0) = (fun _ => 0) := by
      funext; simp [remove,mix,dot,constSum]
    rw [t]; exact .nil
  | @add l u p t h ih =>
    have e : remove m v (fun y => t * p y + u y) =
        fun y => t * remove m v p y + remove m v u y := by
      funext y
      unfold remove mix
      rw [sym m v (fun y => t * p y + u y),addRow,sym m p v,sym m u v]
      grind
    rw [e]
    exact .add _ _ ih

theorem trim {l v a} (h : Span (v::l) a) (m) :
    Span (l.map (remove m v)) (remove m v a) := by
  cases h with
  | @add _ u _ t p =>
    have e : remove m v (fun y => t * v y + u y) = remove m v u := by
      funext
      unfold remove mix
      rw [sym m v (fun y => t * v y + u y),addRow,sym m u v]
      grind
    rw [e]
    exact p.project m v

theorem rowBound (m) (d : Int) (v h a : Row) :
    let s := dot m v v
    s^2 * gain m d h a ≤ gain m (s*d) h (remove m v a) +
      s*d^2 * (dot m h v)^2 := by
  dsimp only [gain,remove]
  rw [sym m h (mix _ _ _ _),linear,linear,sym m a (mix _ _ _ _),linear,
    sym m v (mix _ _ _ _),linear,sym m a h,sym m v h,sym m a v]
  have l := Int.mul_nonneg (norm m v) (square (d * dot m h v - dot m v a))
  grind

theorem peel {l v a} (h : Span (v::l) a) {m} (e : dot m v v = 0) :
    ∃ u, Span l u ∧ ∀ g d, gain m d g a = gain m d g u := by
  cases h with
  | @add _ u _ t p =>
    refine ⟨u,p,?_⟩
    intro g d
    unfold gain
    rw [sym m g (fun y => t * v y + u y),addRow,addRow,null e,null e,
      sym m u (fun y => t * v y + u y),addRow,null e,sym m u g]
    grind

end Modes

end
end TreeColors
