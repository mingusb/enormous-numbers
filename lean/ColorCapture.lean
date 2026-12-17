import ColorProject

namespace TreeColors
noncomputable section
namespace Modes
open Query Suite Classical

def Isometry (m) (H : Table) :=
  ∀ v, total m (fun x => (dot m (H x) v)^2) = dim m * dot m v v

theorem captured {m H} (h : Isometry m H) {l} {A : Table}
    (p : ∀ x, Span l (A x)) (d : Int) :
    score m d H A ≤ (l.length : Int) * dim m * d^2 := by
  generalize eq : l.length = k
  induction k generalizing A d l with
  | zero =>
    obtain rfl : l = [] := List.length_eq_zero_iff.mp eq
    have u : A = fun _ _ => 0 := by
      funext x
      have e (a) (v : Span [] a) : a = fun _ => 0 := by cases v; rfl
      exact e _ (p x)
    simp [u,score,gain,dot,constSum]
  | succ k ih =>
    cases l with
    | nil => simp at eq
    | cons v l =>
      simp only [List.length_cons,Nat.succ.injEq] at eq
      subst k
      rw [Int.natCast_add,Int.natCast_one]
      by_cases e : dot m v v = 0
      · let B (x) := choose (peel (p x) e)
        have r (x) : Span l (B x) := (choose_spec (peel (p x) e)).1
        have a : score m d H A = score m d H B :=
          congrArg (total m) (funext (fun x => (choose_spec (peel (p x) e)).2 _ _))
        rw [a]
        have z := Int.mul_nonneg (Int.le_of_lt (nonempty m)) (square d)
        have t := ih r d rfl
        grind
      let s := dot m v v
      have u : 0 < s := by have := norm m v;unfold s;omega
      let B := fun x => remove m v (A x)
      have g : s^2 * score m d H A ≤ score m (s*d) H B +
          s*d^2 * total m (fun x => (dot m (H x) v)^2) := by
        unfold score
        rw [← mulSum,← mulSum,← addSum]
        exact leSum m (fun x => rowBound m d v (H x) (A x))
      rw [h] at g
      have b : score m (s*d) H B ≤ (l.length : Int) * dim m * (s*d)^2 := by
        have a := ih (A:=B) (fun x => trim (p x) m) (s*d) (List.length_map _)
        exact a
      apply Int.le_of_mul_le_mul_left _ (Int.pow_pos (m:=2) u)
      unfold s at *
      grind

theorem fraction {m H r} (h : Isometry m H) (q : Compressed H r) :
    3 * 2^m ≤ 4 * r := by
  obtain ⟨d,l,A,u,f,p,g⟩ := q
  have a := captured h p d
  have b := g m
  have v := Int.mul_pos (nonempty m) (Int.pow_pos (m:=2) u)
  have t : 3 * dim m ≤ 4 * (l.length : Int) := by
    apply Int.le_of_mul_le_mul_left _ v
    grind
  apply Nat.le_trans _ (Nat.mul_le_mul_left 4 f)
  apply Int.ofNat_le.mp
  simpa [dim] using t

def loss (m) (d : Int) (H A : Table) :=
  total m (fun x => total m (fun y => (d * H x y - A x y)^2))

theorem error (m d f A) :
    loss m d (signal f) A + score m d (signal f) A = (dim m*d)^2 := by
  have t (h a : Row) : total m (fun y => (d*h y-a y)^2) + gain m d h a =
      d^2 * dot m h h := by
    have e : (fun y => (d*h y-a y)^2) =
        fun y => d^2 * (h y*h y) + ((-(2*d)) * (h y*a y) + a y*a y) := by
      funext y;grind
    rw [e,addSum,addSum,mulSum,mulSum]
    unfold gain dot
    grind
  unfold loss score
  rw [← addSum]
  simp only [t,signalNorm,constSum]
  grind

end Modes

end
end TreeColors
