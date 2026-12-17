import ColorDial

namespace TreeColors
noncomputable section
namespace Dial

def returns (m t : Nat) := ∃ a b, pair t = (m*a,1+m*b)
def period (k : Nat) := 3*2^k

theorem order (t) : (pair t).1 ≤ (pair t).2 ∧ 0 < (pair t).2 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pair]; simp only;omega

theorem addition (t s : Nat) :
    (pair (t+s)).1 + (pair t).1 * (pair s).1 =
      (pair t).2 * (pair s).1 + (pair t).1 * (pair s).2 ∧
    (pair (t+s)).2 = (pair t).1 * (pair s).1 + (pair t).2 * (pair s).2 := by
  induction s with
  | zero => simp [pair]
  | succ s ih =>
    rw [Nat.add_succ,pair,pair]
    simp only
    grind

theorem shift {m t} (h : returns m t) (s) :
    ∃ a b, pair (t+s) = ((pair s).1+m*a,(pair s).2+m*b) := by
  induction s with
  | zero => simpa [pair,returns] using h
  | succ s ih =>
    obtain ⟨a,b,e⟩ := ih
    refine ⟨b,a+b,?_⟩
    rw [Nat.add_succ,pair,pair,e]
    simp only
    grind

theorem doubled {k t a b} (h : pair t = (2^(k+1)*a,1+2^(k+1)*b)) :
    ∃ c, pair (t+t) = (2^(k+2)*c,1+2^(k+2)*(b+2^k*(a*a+b*b))) := by
  obtain ⟨s,w⟩ := addition t t
  rw [h] at s w
  simp only at s w
  have l := (order t).1
  rw [h] at l
  simp only at l
  have g : a ≤ b := by
    apply Nat.le_of_not_gt
    intro e
    have y := Nat.mul_le_mul_left (2^(k+1)) e
    rw [Nat.mul_succ] at y
    have j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega)
    omega
  obtain ⟨v,r⟩ := Nat.exists_eq_add_of_le g
  subst b
  refine ⟨a+2^k*a*(a+2*v),?_⟩
  rw [Nat.pow_succ _ (k+1),Nat.pow_succ _ k]
  rw [Nat.pow_succ _ k] at s w
  apply Prod.ext <;> simp only <;> grind

theorem lift (k) : ∃ a b, pair (period k) = (2^(k+1)*a,1+2^(k+1)*b) ∧ b%2=1 := by
  induction k with
  | zero => exact ⟨1,1,rfl,rfl⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨2,3,rfl,rfl⟩
    | succ k =>
      obtain ⟨a,b,e,h⟩ := ih
      obtain ⟨c,q⟩ := doubled e
      rw [show period (k+1+1)=period (k+1)+period (k+1) by
        unfold period; rw [Nat.pow_succ _ (k+1),← Nat.mul_assoc];omega]
      refine ⟨c,_,q,?_⟩
      rw [Nat.pow_succ _ k,show 2^k*2*(a*a+b*b)=2*(2^k*(a*a+b*b)) by ac_rfl]
      omega

theorem arrives (k) : returns (2^(k+1)) (period k) := by
  obtain ⟨a,b,e,_⟩ := lift k
  exact ⟨a,b,e⟩

theorem sharp (k) : ¬returns (2^(k+2)) (period k) := by
  obtain ⟨a,b,e,w⟩ := lift k
  rintro ⟨c,d,q⟩
  rw [e,Nat.pow_succ _ (k+1),Nat.mul_assoc _ 2 d] at q
  have t : b = 2*d := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
    (Nat.add_left_cancel (congrArg Prod.snd q))
  omega

theorem divides {m t} :
    returns m t ↔ m ∣ (pair t).1 ∧ m ∣ (pair t).2-1 := by
  constructor
  · rintro ⟨a,b,e⟩
    rw [e]
    exact ⟨⟨a,rfl⟩,⟨b,by simp⟩⟩
  rintro ⟨⟨a,e⟩,⟨b,g⟩⟩
  have q := (order t).2
  exact ⟨a,b,Prod.ext e (by simp only;omega)⟩

theorem cancel {m t s} (h : returns m t) (v : returns m (t+s)) : returns m s := by
  obtain ⟨a,b,e⟩ := shift h s
  rw [divides,e] at v
  simp only at v
  have g := (order s).2
  rw [show (pair s).2 + m*b - 1=(pair s).2-1+m*b by omega] at v
  exact divides.mpr ⟨(Nat.dvd_add_iff_left (Nat.dvd_mul_right m a)).mpr v.1,
    (Nat.dvd_add_iff_left (Nat.dvd_mul_right m b)).mpr v.2⟩

theorem first (k t) (p : 0 < t) (h : returns (2^(k+1)) t) : period k ≤ t := by
  induction k generalizing t with
  | zero =>
    apply Nat.le_of_not_gt
    intro g
    have u : t=1 ∨ t=2 := by change t < 3 at g;omega
    rw [divides] at h
    rcases u with rfl|rfl <;> revert h <;> decide
  | succ k ih =>
    have d := Nat.pow_dvd_pow 2 (Nat.le_succ (k+1))
    have r := divides.mp h
    have v := divides.mpr ⟨Nat.dvd_trans d r.1,Nat.dvd_trans d r.2⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (ih _ p v)
    have y : 0 < s := Nat.pos_of_ne_zero fun w => sharp k (by simpa [w] using h)
    have u := ih s y (cancel (arrives k) v)
    rw [show period (k+1)=period k+period k by
      unfold period; rw [Nat.pow_succ,← Nat.mul_assoc];omega]
    omega

end Dial

end
end TreeColors
