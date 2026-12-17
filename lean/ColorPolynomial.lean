import ColorBrackets

namespace TreeColors
open Classical
noncomputable section
namespace Powers

abbrev Pair := Nat × Nat
abbrev Dye := Nat → Nat → Nat
def points (r : Nat) (p : Pair) :=
  p.1 :: (List.range r).map (fun i => p.1 + p.2^(i+1))

def present (n N : Nat) (C : Dye) :=
  ∃ (s : Nat → Pair) (c : Nat),
    let l := n+(s 0).1+2
    (∀ i, i < l → 2 ≤ (s i).2 ∧ ∀ x ∈ points (n+i) (s i), x < N) ∧
    ∀ i j, i < j → j < l → ∀ x ∈ points (n+i) (s i), ∀ y ∈ points (n+j) (s j),
      x < y ∧ C x y = c

def all (n N : Nat) := ∀ C : Dye, (∀ x y, C x y < n) → present n N C
def size (n : Nat) := minimum (all n)

end Powers

def fiftiethEntry := Powers.size fortyNinthEntry

namespace PET

abbrev Poly := Nat → Int
abbrev Family := List Poly
def nilp : Poly := fun _ => 0
def sub (p q : Poly) : Poly := fun t => p t - q t
def shift (p : Poly) (h : Nat) : Poly := fun t => p (t+h) - p h
def diff (p : Poly) (h : Nat) := sub (shift p h) p
def deg : Nat → Poly → Prop
  | 0,p => p = nilp
  | d+1,p => ∀ h, deg d (diff p h)

variable {d : Nat} {p q : Poly}

theorem origin (e : deg d p) : p 0 = 0 := by
  induction d generalizing p with
  | zero => rw [deg] at e;rw [e];rfl
  | succ d ih =>
    rw [deg] at e
    have t := ih (e 0)
    simp [diff,shift,sub] at t
    exact t

theorem zero (d) : deg d nilp := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [deg]
    intro h
    rw [show diff nilp h = nilp by funext;simp [diff,shift,sub,nilp]]
    exact ih

theorem next (e : deg d p) : deg (d+1) p := by
  induction d generalizing p with
  | zero =>
    rw [deg] at e
    rw [e]
    exact zero _
  | succ d ih =>
    rw [deg] at e ⊢
    exact fun h => ih (e h)

theorem minus (e : deg d p) (f : deg d q) : deg d (sub p q) := by
  induction d generalizing p q with
  | zero =>
    rw [deg] at e f ⊢
    rw [e,f]
    funext; simp [sub,nilp]
  | succ d ih =>
    rw [deg] at e f ⊢
    intro h
    rw [show diff (sub p q) h = sub (diff p h) (diff q h) by
      funext; simp only [diff,sub,shift];omega]
    exact ih (e h) (f h)

theorem add (e : deg d p) (f : deg d q) : deg d (fun x => p x + q x) := by
  rw [show (fun x => p x + q x) = sub p (sub nilp q) by
    funext;simp [sub,nilp]]
  exact minus e (minus (zero _) f)

theorem shifted (e : deg (d+1) p) (h) : deg (d+1) (shift p h) := by
  have s : deg d (diff p h) := e h
  have r := add (next s) e
  simpa [diff,sub] using r

theorem constant (c : Int) (e : deg d p) : deg d (fun x => c*p x) := by
  induction d generalizing p with
  | zero => rw [deg] at e ⊢;rw [e]; funext; simp [nilp]
  | succ d ih =>
    rw [deg] at e ⊢
    intro h
    rw [show diff (fun x => c*p x) h = fun x => c*diff p h x by
      funext; simp [diff,shift,sub,Int.mul_sub]]
    exact ih (e h)

theorem line : deg 1 (fun t => (t : Int)) := by
  intro h
  change diff _ _ = nilp
  funext
  simp [diff,shift,sub,nilp]

theorem widen {r s} (e : deg r p) (h : r ≤ s) : deg s p := by
  induction h with
  | refl => exact e
  | step _ ih => exact next ih

theorem higher (e : deg d p) : deg (d+1) (fun x => (x : Int)*p x) := by
  induction d generalizing p with
  | zero =>
    rw [deg] at e
    rw [e, show (fun x : Nat => (x : Int)*nilp x) = nilp by funext; simp [nilp]]
    exact zero _
  | succ d ih =>
    intro h
    have a := ih (e h)
    have v := add (constant (p h) (widen line (by omega : 1 ≤ d+1))) (constant h (shifted e h))
    have q := add a v
    have t : diff (fun x => (x : Int)*p x) h =
        fun x : Nat => (x : Int)*diff p h x + (p h*x + h*shift p h x) := by
      funext; simp only [diff,shift,sub,Int.natCast_add];grind
    rw [t]
    exact q

def power (i t : Nat) : Int := (t : Int)^(i+1)

theorem monomial (i) : deg (i+1) (power i) := by
  induction i with
  | zero =>
    rw [show power 0 = (fun x : Nat => (x : Int)) by funext; simp [power,Int.pow_succ]]
    exact line
  | succ i ih =>
    rw [show power (i+1) = (fun x : Nat => (x : Int)*power i x) by
      funext; simp only [power,Int.pow_succ,Int.mul_comm]]
    exact higher ih

def small (d) (F : Family) := ∀ p ∈ F, deg d p
def crop (F : Family) (p : Poly) (n : Nat) : Family :=
  (F.filter (fun q => decide (q ≠ nilp))).flatMap fun q =>
    (List.range (n+1)).map (fun h => sub (shift q h) p)

theorem member {F n f} :
    f ∈ crop F p n ↔ ∃ q ∈ F, q ≠ nilp ∧ ∃ h ≤ n, sub (shift q h) p = f := by
  simp [crop,Nat.lt_succ_iff]
  grind

theorem closed {F} (e : small (d+1) F) (b : deg (d+1) p) (n) :
    small (d+1) (crop F p n) := by
  intro z u
  obtain ⟨q,v,_,h,_,rfl⟩ := member.mp u
  exact minus (shifted (e _ v) h) b

end PET

end
end TreeColors
