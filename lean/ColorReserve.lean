import ColorCarries

/-! Lower bounds on the base reached before a prescribed reserve is
exhausted. A reserve is a function of the current base. -/
namespace TreeColors
noncomputable section
namespace Radix
open Vectors PlotScale

def Track (n : Nat) (V : Rate) :=
  ∀ b, n ≤ b → V (b+1) = change b (b+1) (V b) - 1
def Save (P : Rate) := ∀ b, 2 ≤ b → P (b+1) ≤ change b (b+1) (P b)

def Buys (n low shift : Nat) (V R g : Rate) :=
  ∀ P, Save P → ∀ b, n ≤ b → ∀ x, low ≤ x → x+shift ≤ b →
    P b + R b ≤ V b → ∃ c ≥ b, g x + shift ≤ c ∧ P c ≤ V c

variable {n : Nat} {V P Q : Rate}

theorem add (p : Save P) (q : Save Q) : Save (fun b => P b + Q b) := by
  intro b h
  exact Nat.le_trans (Nat.add_le_add (p b h) (q b h)) (superadd h (Nat.lt_succ_self b) _ _)

theorem copies (p : Save P) (i) : Save (fun b => i*P b) := by
  intro b h
  exact Nat.le_trans (Nat.mul_le_mul_left _ (p b h)) (many h (Nat.lt_succ_self b) _ _)

theorem const (i) : Save (fun _ => i) :=
  fun b h => expand h (Nat.le_succ b) _

theorem pow (p : Save P) : Save (fun b => b^(P b)) := by
  intro b h
  rw [onPower h]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (p b h)

theorem several {g R : Rate} {a s : Nat}
    (u : Buys n a s V R g) (z : Save R) (up : ∀ x, a ≤ x → x ≤ g x)
    (p : Save P) (i b : Nat) (h : n ≤ b) (x : Nat) (v : a ≤ x) (w : x+s ≤ b)
    (r : P b + i * R b ≤ V b) :
    ∃ c ≥ b, repeatOp g i x + s ≤ c ∧ P c ≤ V c := by
  induction i generalizing b x with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at r
    exact ⟨b,Nat.le_refl _,w,r⟩
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at r
    obtain ⟨t,j,l,m⟩ := u _ (add p (copies z i)) _ h x v w r
    obtain ⟨c,d,e,f⟩ := ih t (Nat.le_trans h j) (g x) (Nat.le_trans v (up _ v)) l m
    rw [turn]
    exact ⟨c,Nat.le_trans j d,e,f⟩

theorem tick (w : Track n V) (p : Save P) {b x}
    (h : n ≤ b) (a : 2 ≤ b) (pos : 0 < x) (r : P b + x ≤ V b) :
    P (b+1) + (change b (b+1) x - 1) ≤ V (b+1) := by
  have u : change b (b+1) (P b) + change b (b+1) x ≤ change b (b+1) (V b) :=
    Nat.le_trans (superadd a (Nat.lt_succ_self b) _ _)
      (Ramsey.weak (mono a (Nat.le_succ _)) r)
  have z := p _ a
  have t : x ≤ change b (b+1) x := expand a (Nat.le_succ b) x
  rw [w b h]
  omega

theorem buysPow (h : 2 ≤ n) (w : Track n V) (k : Nat) :
    Buys n 0 1 V (fun b => b^k) (finish k) := by
  induction k with
  | zero =>
    intro P p b a x _ r m
    obtain t := tick w p a (Nat.le_trans h a) (Nat.pow_pos (by omega : 0 < b)) m
    exact ⟨b+1,by omega,by change x+1+1 ≤ b+1; omega,Nat.le_trans (Nat.le_add_right ..) t⟩
  | succ k ih =>
    intro P p b a x u r m
    have g : 2 ≤ b := by omega
    have t := tick w p a g (Nat.pow_pos (by omega : 0 < b)) m
    rw [onPower g] at t
    have q : k+1 ≤ change b (b+1) (k+1) := expand g (Nat.le_succ b) _
    have d : (b+1)^(k+1) ≤ (b+1)^change b (b+1) (k+1) := Nat.pow_le_pow_right (Nat.succ_pos b) q
    rw [Nat.pow_succ,Nat.mul_comm,Nat.succ_mul] at d
    have y := Nat.mul_le_mul_right ((b+1)^k) r
    have z : 0 < (b+1)^k := Nat.pow_pos (Nat.succ_pos b)
    obtain ⟨c,l,e,f⟩ := several ih (pow (const k)) (fun i _ => Nat.le_of_lt (further k i))
      p (x+1) (b+1) (by omega) x u (by omega)
      (by change P (b+1)+(x+1)*(b+1)^k ≤ _; omega)
    exact ⟨c,by omega,e,f⟩

theorem oneBig (w : Track n V) (p : Save P) {b : Nat} (l : 4 ≤ n) (a : n ≤ b)
    (m : P b + b^b ≤ V b) :
    ∃ c ≥ b, unit b + b < c ∧ P c ≤ V c := by
  have g : 2 ≤ b := by omega
  have t := tick w p a g (Nat.pow_pos (by omega : 0 < b)) m
  rw [onPower g,onBase g] at t
  have f : (b+1)^b < (b+1)^(b+1) := Nat.pow_lt_pow_right (by omega : 1 < b+1) (Nat.lt_succ_self b)
  obtain ⟨c,e,u,v⟩ := buysPow (by omega) w b P p (b+1) (by omega)
    b (Nat.zero_le _) (Nat.le_refl _) (by change P (b+1)+(b+1)^b ≤ _; omega)
  let r := b-3
  let j := repeatOp (finish (0+r+2)) b b
  have i : arrows b (r+1) b ≤ j :=
    compareRepeats (grows (0+r)) (scale (by omega : 4 ≤ b) r 0)
      (by omega : 1 ≤ b) (Nat.le_refl b) b
  have base : b ≤ j := longer (grows (0+r)) b (Nat.zero_le b)
  have d : j+j+1 ≤ finish (0+r+3) b := by
    rw [finish]
    exact double (0+r+1) j
  rw [show 0+r+3=b by unfold r; omega] at d
  rw [show r+1=b-2 by unfold r; omega] at i
  exact ⟨c,by omega,by unfold unit; omega,v⟩

def towerStep (t : Nat) := repeatOp unit t t
def window (n : Nat) := repeatOp towerStep n n

theorem baseSave : Save id := fun b h => Nat.le_of_eq (onBase h (b+1)).symm

theorem bigSave : Save (fun b => b*b^b) := by
  intro b h
  have a := pow (add baseSave (const 1)) b h
  change (b+1)^(b+1+1) ≤ change b (b+1) (b^(b+1)) at a
  rw [Nat.pow_succ,Nat.pow_succ b b, Nat.mul_comm ((b+1)^(b+1)),Nat.mul_comm (b^b)] at a
  exact a

theorem paysUnit (w : Track n V) (h : 4 ≤ n) : Buys n 4 0 V (fun b => b^b) unit := by
  intro P p b a x z s r
  obtain ⟨c,m,v,l⟩ := oneBig w p h a r
  have t := monotone z (show x ≤ b by omega)
  exact ⟨c,m,by omega,l⟩

theorem paysGroup (w : Track n V) (h : 4 ≤ n) :
    Buys n 4 0 V (fun b => b*b^b) towerStep := by
  intro P p b a x z s r
  have d := Nat.mul_le_mul_right (b^b) (show x ≤ b by omega)
  exact several (paysUnit w h) (pow baseSave) (fun i g => Nat.le_of_lt (rise g)) p x b a x z s
    (Nat.le_trans (Nat.add_le_add_left d _) r)

theorem enough {n} (h : 4 ≤ n) :
    1 + n^n + (n+1)*(n*n^n) ≤ n^(n^n) := by
  have g := Nat.pow_le_pow_right (show 0 < n by omega) (show 2 ≤ n by omega)
  rw [Nat.pow_two] at g
  have d := Nat.mul_le_mul_right n h
  have m : (n+1)+2 ≤ n^n := by omega
  have e := Nat.pow_le_pow_right (show 0 < n by omega) m
  rw [Nat.pow_add,Nat.pow_two,Nat.pow_succ,Nat.mul_comm (n^n),Nat.mul_comm (n*n^n)] at e
  have u : n+1+1 ≤ n*n := by omega
  have v := Nat.mul_le_mul_right (n*n^n) u
  have c := Nat.mul_le_mul_right (n^n) h
  have a : 0 < n^n := Nat.pow_pos (by omega)
  rw [Nat.succ_mul] at v
  omega

end Radix

end
end TreeColors
