import FusionIteration

namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

def scan (f : Rate) : Rate
  | 0 => 0
  | j+1 => max (scan f j) (f j)

def upper (f : Rate) (x : Nat) := scan f (x+1)

theorem scanned {f : Rate} (h : j < n) : f j ≤ scan f n := by
  induction n with
  | zero => omega
  | succ i ih =>
    rw [scan]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | l
    · rw [e];exact Nat.le_max_right _ _
    exact Nat.le_trans (ih l) (Nat.le_max_left _ _)

theorem Source.scan {f : Rate} (a : Source f n) : Source (Fusion.scan f) (n+32) := by
  have g : Source (fun i r : Nat => max r (f i)) (n+12) := by
    intro u v
    let s := openLab u v
    have p := Domain.num
    have t := p.fn p
    have x := ((a.use (push s Nat)).ap (here s Nat) p).under Nat
    have y := ((supplied in5_7).use _).ap (here (push s Nat) Nat) t
    exact (p.lam t (p.lam p (y.ap x p))).weaken (by omega)
  exact (Domain.num.recursion (f:=Fusion.scan f) (number 0) g rfl
    (fun _ => rfl)).weaken (by omega)

theorem Source.upper {f : Rate} (a : Source f n) : Source (Fusion.upper f) (n+40) := by
  intro u v
  have y := (here (openLab u v) Nat).advance
  exact (Domain.num.lam Domain.num ((a.scan.use _).ap y Domain.num)).weaken (by omega)

theorem Source.respond {f : Rate} (a : Source f n) (u v : Rate) :
    Hit (openLab u v) (fun _ i => Fusion.upper f (u i)) (n+48) := by
  let s := openLab u v
  have b := (labLeft (push s Nat)).ap (here s Nat) Domain.num
  exact (Domain.num.lam Domain.num ((a.upper.use _).ap b Domain.num)).weaken (by omega)

abbrev mass := population medium

/-- No monotonicity condition on f. The same collision handles every
starting point x that does not exceed the current population. -/
theorem follows {f : Rate} (a : Source f k) (q : k+48 ≤ n) (e : j ≤ mass m n) :
    2^(n+f j) < mass (m+1) n := by
  have h := (a.respond (mass m) (mass 0)).paid q
  have b : f j ≤ upper f (mass m n) := scanned (Nat.lt_succ_of_le e)
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left b n)) (Nat.lt_of_lt_of_le h (splitAt _ _ 0 _))

def stepLimit := 2^128
def available (f : Rate) := Source f stepLimit

/-- A numerical path may adapt the chosen reaction and its argument.
Its successive points are bounded by the output of the chosen reaction. -/
inductive Path (s : Nat) : Nat → Nat → Prop where
  | begin (x : Nat) (a : x ≤ s) : Path s 0 x
  | move {l x y j : Nat} {f : Rate} (p : Path s l x) (a : available f)
      (b : j ≤ x) (h : y ≤ 2^(s+f j)) : Path s (l+1) y

theorem followsPath {x} (p : Path n k x) (e : stepLimit+48 ≤ n) : x < mass k n := by
  induction p with
  | begin x a => exact Nat.lt_of_le_of_lt a (starting _ _ _)
  | move p a b h ih =>
    exact Nat.lt_of_le_of_lt h (follows a e (Nat.le_trans b (Nat.le_of_lt ih)))

theorem pathBound {x} (p : Path n k x) (e : stepLimit+48 ≤ n) (a : k ≤ n) :
    x < runAt medium n :=
  Nat.lt_of_lt_of_le (followsPath p e) (older a _)

theorem atBirth : stepLimit+48 ≤ patterns medium :=
  Nat.le_trans (by unfold stepLimit;decide) initialRoom

def scale := runAt medium (patterns medium)

theorem secondRoom : patterns medium < scale := starting _ _ _
theorem atScale : stepLimit+48 ≤ scale := Nat.le_trans atBirth (Nat.le_of_lt secondRoom)

theorem launch {x} (p : Path (patterns medium) k x) (h : k ≤ patterns medium) : x < scale :=
  pathBound p atBirth h

theorem shield {x} (p : Path scale k x) (h : k ≤ scale) : x < TreeColors.hundredFifthEntry :=
  pathBound p atScale h

end
end Fusion
