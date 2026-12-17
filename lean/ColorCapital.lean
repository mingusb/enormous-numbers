import ColorCrossing

namespace TreeColors
open Classical
noncomputable section
namespace Capital

abbrev History := List Bool
abbrev Account := History → Nat

def fair (m : Nat) (w : Account) :=
  w [] = m ∧ ∀ h, w h ≤ 2*m ∧ w (false::h) + w (true::h) = 2*w h

def total (f : Account) : Nat → Account
  | 0 => f
  | k+1 => fun h => total f k (false::h) + total f k (true::h)

def noisy (w : Account) : Nat → Account
  | 0 => fun _ => 0
  | k+1 => fun h => if w (false::h) = w h ∧ w (true::h) = w h
      then noisy w k (false::h) + noisy w k (true::h) else 2^(k+1)

def good (w : Account) (t l : Nat) :=
  2 * total (noisy w l) t [] < 2^(t+l)

def enough (g : Rate) (n b : Nat) :=
  ∀ w, fair (n+1) w → ∃ t, n ≤ t ∧ t ≤ b ∧ good w t (g t - t)

def delay : Nat → Rate
  | 0 => fun n => n+1
  | d+1 => fun n => minimum (enough (delay d) n)

end Capital

def fortyNinthEntry := Capital.delay fortyEighthEntry fortyEighthEntry

namespace Capital

variable {m : Nat} {w : Account}
def energy (w : Account) : Account := fun h => w h * w h

theorem gap {a b c : Nat} (e : a+b=2*c) (q : ¬(a=c ∧ b=c)) :
    2*c*c+2 ≤ a*a+b*b := by
  have aux (x y) (h : x<c) (f : x+y=2*c) : 2*c*c+2 ≤ x*x+y*y := by
    obtain ⟨r,s⟩ := Nat.exists_eq_add_of_le h
    rw [show y=(x+1+r)+(1+r) by omega,s]
    grind
  by_cases h : a<c
  · exact aux a b h e
  rw [Nat.add_comm (a*a)]
  exact aux b a (by omega) (by omega)

theorem localBound (e : fair m w) (k) (h) :
    2^k * energy w h + noisy w k h ≤ total (energy w) k h := by
  induction k generalizing h with
  | zero => simp [total,noisy]
  | succ k ih =>
    have s := ih (false::h)
    have t := ih (true::h)
    rw [total,noisy,Nat.pow_succ]
    unfold energy at *
    dsimp only
    split
    next e =>
      rw [e.1] at s
      rw [e.2] at t
      grind
    next u =>
      have g := Nat.mul_le_mul_left (2^k) (gap (e.2 h).2 u)
      grind

theorem block (e : fair m w) (k t) (h) :
    2^k * total (energy w) t h + total (noisy w k) t h ≤ total (energy w) (t+k) h := by
  induction t generalizing h with
  | zero => rw [Nat.zero_add]; exact localBound e k h
  | succ t ih =>
    have u := ih (false::h)
    have v := ih (true::h)
    rw [Nat.succ_add,total,total,total]
    dsimp only
    grind

theorem charge (e : fair m w) {t k r} (q : ¬good w t k)
    (p : 2^t * r ≤ 2 * total (energy w) t []) :
    2^(t+k) * (r+1) ≤ 2 * total (energy w) (t+k) [] := by
  have u := Nat.mul_le_mul_left (2^k) p
  have g := block e k t []
  unfold good at q
  rw [Nat.pow_add] at q ⊢
  grind

def next (g : Rate) (t : Nat) := t+(g t - t)

theorem tick (g : Rate) (n k) : n ≤ repeatOp (next g) k n := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem mean (e : fair m w) (k h) : total w k h = 2^k*w h := by
  induction k generalizing h with
  | zero => simp [total]
  | succ k ih =>
    rw [total,Nat.pow_succ]
    dsimp only
    rw [ih,ih,← Nat.mul_add,(e.2 h).2,Nat.mul_assoc]

theorem tight (e : fair m w) (k h) : total (energy w) k h ≤ 2*m*total w k h := by
  induction k generalizing h with
  | zero => exact Nat.mul_le_mul_right _ (e.2 h).1
  | succ k ih =>
    rw [total,total]
    dsimp only
    rw [Nat.mul_add]
    exact Nat.add_le_add (ih _) (ih _)

theorem bank (g : Rate) (n k) (e : fair m w)
    (v : ∀ t, n ≤ t → t ≤ repeatOp (next g) k n → ¬good w t (g t - t)) :
    let b := repeatOp (next g) k n
    2^b * (2*m*m+k) ≤ 2 * total (energy w) b [] := by
  induction k with
  | zero =>
    have t := localBound e n []
    rw [energy,e.1] at t
    rw [repeatOp]
    dsimp only
    grind
  | succ k ih =>
    have h : repeatOp (next g) k n ≤ repeatOp (next g) (k+1) n := Nat.le_add_right ..
    exact charge e (v _ (tick _ _ _) h) (ih (fun t r p => v t r (Nat.le_trans p h)))

theorem certain (g : Rate) (n) :
    enough g n (repeatOp (next g) (2*(n+1)*(n+1)+1) n) := by
  let m := n+1
  let t := repeatOp (next g) (2*m*m+1) n
  intro w e
  apply Classical.byContradiction
  intro b
  have u := bank g n (2*m*m+1) e (fun s l h p =>
    b ⟨s,l,h,p⟩)
  have c := tight e t []
  rw [mean e,e.1] at c
  have r := Nat.le_trans u (Nat.mul_le_mul_left 2 c)
  change 2^t*(2*m*m+(2*m*m+1)) ≤ 2*(2*m*(2^t*m)) at r
  have l : 0 < 2^t := Nat.pow_pos (by decide)
  grind


end Capital

end
end TreeColors
