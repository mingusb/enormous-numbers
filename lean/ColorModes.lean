import ColorTranscendence

namespace TreeColors
noncomputable section
namespace Modes
open Query Suite

abbrev Row := Tape → Int
abbrev Table := Tape → Row

def total (m : Nat) (p : Row) : Int := ((inputs m).map p).sum
def dim (m : Nat) : Int := 2^m
def dot (m : Nat) (p q : Row) := total m (fun x => p x * q x)

inductive Span : List Row → Row → Prop
  | nil : Span [] (fun _ => 0)
  | add {l u} (v : Row) (a : Int) : Span l u →
      Span (v::l) (fun y => a * v y + u y)

def signal (f : Tape → Bool) (x y : Tape) : Int :=
  if f (Wire.masked x y) then -1 else 1

def gain (m : Nat) (d : Int) (h a : Row) :=
  2 * d * dot m h a - dot m a a

def score (m : Nat) (d : Int) (H A : Table) :=
  total m (fun x => gain m d (H x) (A x))

/-- The fraction of squared error removed from the zero approximation
must be at least 3/4 on every finite input square. -/
def Compressed (H : Table) (r : Nat) :=
  ∃ (d : Int) (l : List Row) (A : Table), 0 < d ∧ l.length ≤ r ∧
    (∀ x, Span l (A x)) ∧ ∀ m, 3 * (dim m * d)^2 ≤ 4 * score m d H A

def Enough (n r : Nat) := ∀ f, Allowed n f → Compressed (signal f) r
def width (n : Nat) := minimum (Enough n)

end Modes

def fortiethEntry := Modes.width thirtyNinthEntry

namespace Modes
open Query Suite

theorem split (m) (p : Row) :
    total (m+1) p = total m (fun x => p (front false x)) +
      total m (fun x => p (front true x)) := by
  simp only [total,inputs,List.map_append,List.sum_append,List.map_map,Function.comp_def]

theorem size (m : Nat) : dim (m+1) = 2 * dim m := by
  rw [dim,dim,Int.pow_succ,Int.mul_comm]

theorem nonempty (m) : 0 < dim m := Int.pow_pos (by decide)

theorem constSum (m) (c : Int) : total m (fun _ => c) = dim m * c := by
  induction m with
  | zero => simp [total,inputs,dim]
  | succ m h => rw [split,h,size];grind

theorem addSum (m) (f g : Row) :
    total m (fun x => f x + g x) = total m f + total m g := by
  induction m generalizing f g with
  | zero => simp [total,inputs]
  | succ m h =>
    rw [split,split m f,split m g,h (fun x => f (front false x)) (fun x => g (front false x)),
      h (fun x => f (front true x)) (fun x => g (front true x))]
    omega

theorem mulSum (m) (c : Int) (f : Row) :
    total m (fun x => c * f x) = c * total m f := by
  induction m generalizing f with
  | zero => simp [total,inputs]
  | succ m h =>
    rw [split,split m f,h (fun x => f (front false x)),h (fun x => f (front true x)),Int.mul_add]

theorem leSum (m) {p q : Row} (h : ∀ x, p x ≤ q x) :
    total m p ≤ total m q := by
  induction m generalizing p q with
  | zero => simpa [total,inputs] using h Blank
  | succ m ih =>
    rw [split,split m q]
    exact Int.add_le_add (ih (fun _ => h _)) (ih (fun _ => h _))

theorem square (a : Int) : 0 ≤ a*a := by
  by_cases e : 0 ≤ a
  · exact Int.mul_nonneg e e
  have u := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -a)
  simpa only [Int.neg_mul_neg] using u

theorem norm (m) (f : Row) : 0 ≤ dot m f f := by
  have u := leSum m (p:=fun _ => 0) (q:=fun x => f x*f x) (fun x => square _)
  simpa [constSum,dot] using u

theorem Span.zero (l : List Row) : Span l (fun _ => 0) := by
  induction l with
  | nil => exact .nil
  | cons v l ih => simpa using Span.add v 0 ih

theorem Span.member {p : Row} {l : List Row} (e : p ∈ l) : Span l p := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    rcases List.mem_cons.mp e with rfl|a
    · simpa using Span.add p 1 (Span.zero l)
    simpa using Span.add v 0 (ih a)

theorem signalNorm (m f x) : dot m (signal f x) (signal f x) = dim m := by
  have e : (fun y => signal f x y * signal f x y) = (fun _ : Tape => (1 : Int)) := by
    funext y
    unfold signal
    split <;> decide
  rw [dot,e,constSum,Int.mul_one]

theorem enoughRows (n) : Enough n (2^horizon n) := by
  intro f h
  let l := (inputs (horizon n)).map (signal f)
  refine ⟨1,l,signal f,by decide,by simp [l,Suite.length],?_,?_⟩
  · intro x
    obtain ⟨y,u,e⟩ := sampleOf (horizon n) x
    apply Span.member
    refine List.mem_map.mpr ⟨y,u,?_⟩
    funext t
    have k : f (Wire.masked x t) = f (Wire.masked y t) := by
      apply universal n _ h
      intro i a
      unfold Wire.masked
      rw [e i a]
    simp only [signal,k]
  intro m
  simp only [score,gain,signalNorm,constSum]
  have := square (dim m)
  grind

theorem optimum (n) : Enough n (width n) ∧ ∀ r, Enough n r → width n ≤ r :=
  minimumSpec (P:=Enough n) ⟨_,enoughRows n⟩

end Modes

end
end TreeColors
