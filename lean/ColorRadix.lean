import ColorBracket

/-! Hereditary base notation. Each fork contributes a power of the
base, plus a remainder. Equal exponents encode repeated summands. -/
namespace TreeColors
open Classical
noncomputable section
namespace Radix

inductive Term
  | zero
  | node (exponent rest : Term)
open Term

def val (b : Nat) : Term → Nat
  | zero => 0
  | node e t => b ^ val b e + val b t

def Normal (b : Nat) : Term → Prop
  | zero => True
  | node e t => Normal b e ∧ Normal b t ∧ val b (node e t) < b ^ (val b e + 1)

def notationAt (b x : Nat) : Term :=
  if a : ∃ t, Normal b t ∧ val b t = x then choose a else zero

def change (b c x : Nat) := val c (notationAt b x)

variable {b c : Nat}

theorem above (h : 2 ≤ b) (x : Nat) : x < b ^ x :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left h x)

theorem power (h : 2 ≤ b) (x : Nat) (p : 0 < x) :
    ∃ e, b^e ≤ x ∧ x < b^(e+1) := by
  have m : ∀ i : Nat, b^i ≤ x → i ≤ x := fun i z =>
    Nat.le_trans (Nat.le_of_lt (above h i)) z
  obtain ⟨l,u⟩ := hasPeak (P:=fun i : Nat => b^i ≤ x) m ⟨0,p⟩
  exact ⟨_,l,Nat.lt_of_not_ge (fun v => Nat.not_succ_le_self _ (u _ v))⟩

theorem represent (h : 2 ≤ b) (x : Nat) : ∃ t, Normal b t ∧ val b t = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases p : x = 0
    · exact ⟨zero,trivial,p.symm⟩
    obtain ⟨k,l,w⟩ := power h x (by omega)
    have t := above h k
    obtain ⟨e,a,s⟩ := ih k (by omega)
    obtain ⟨r,u,v⟩ := ih (x-b^k) (by omega)
    have f : val b (node e r) = x := by rw [val,s,v,Nat.add_sub_of_le l]
    exact ⟨node e r,⟨a,u,by rw [f,s]; exact w⟩,f⟩

theorem note (h : 2 ≤ b) (x) : Normal b (notationAt b x) ∧ val b (notationAt b x) = x := by
  unfold notationAt
  rw [dite_eq_left (represent h x)]
  exact choose_spec (represent h x)

theorem headLE (h : 2 ≤ b) {e f r s : Term} (y : Normal b (node f s))
    (v : val b (node e r) ≤ val b (node f s)) : val b e ≤ val b f := by
  have k := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) v) y.2.2
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right h).mp k)

theorem unique (h : 2 ≤ b) {t u} (x : Normal b t) (y : Normal b u)
    (e : val b t = val b u) : t = u := by
  induction t generalizing u with
  | zero =>
    cases u with
    | zero => rfl
    | node f s => have := above h (val b f); rw [val,val] at e; omega
  | node p r ip ir =>
    cases u with
    | zero => have := above h (val b p); rw [val,val] at e; omega
    | node f s =>
      have g := Nat.le_antisymm (headLE h y (Nat.le_of_eq e)) (headLE h x (Nat.le_of_eq e.symm))
      obtain rfl := ip x.1 y.1 g
      rw [val,val] at e
      exact congrArg (node p) (ir x.2.1 y.2.1 (Nat.add_left_cancel e))

structure Transfer (b c : Nat) (t : Term) : Prop where
  norm : Normal c t
  strict : ∀ u, Normal b u → val b t < val b u → val c t < val c u
  band : ∀ u, Normal b u → ∀ m, m ≤ b → val b t < m*b^(val b u) → val c t < m*c^(val c u)

theorem mulPos {a d : Nat} (h : 0 < a)  : d ≤ a*d := by
  have w := Nat.mul_le_mul_right d (show 1 ≤ a from h)
  rwa [Nat.one_mul] at w

theorem raise (h : 2 ≤ b) (l : b ≤ c) (t : Term) (a : Normal b t) :
    Transfer b c t := by
  have pos : 0 < c := by omega
  induction t with
  | zero =>
    refine ⟨trivial,?_,?_⟩
    · rintro (_|⟨p,r⟩) _ t
      · exact False.elim (Nat.lt_irrefl _ t)
      rw [val,val]
      exact Nat.lt_of_lt_of_le (Nat.pow_pos pos) (Nat.le_add_right _ _)
    intro u _ m _ x
    have g : 0 < m := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.zero_mul] at x; omega)
    exact Nat.mul_pos g (Nat.pow_pos pos)
  | node p r ip ir =>
    have xp := ip a.1
    have xr := ir a.2.1
    have low : val b r < (b-1)*b^(val b p) := by
      have s := a.2.2
      rw [val,Nat.pow_succ,Nat.mul_comm (b^val b p)] at s
      have w : (b-1+1)*b^(val b p) = b*b^(val b p) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [Nat.succ_mul] at w
      omega
    have bound := xr.band p a.1 _ (Nat.sub_le b 1) low
    have fine : val c (node p r) < b*c^val c p := by
      have w : (b-1+1)*c^val c p = b*c^val c p := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [Nat.succ_mul] at w
      rw [val]
      omega
    have top : val c (node p r) < c^(val c p + 1) := by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.lt_of_lt_of_le fine (Nat.mul_le_mul_right _ l)
    refine ⟨⟨xp.norm,xr.norm,top⟩,?_,?_⟩
    · intro u y v
      cases u with
      | zero => rw [val] at v; omega
      | node e s =>
        rcases Nat.eq_or_lt_of_le (headLE h y (Nat.le_of_lt v)) with eq|g
        · obtain rfl := unique h a.1 y.1 eq
          rw [val,val] at v ⊢
          exact Nat.add_lt_add_left (xr.strict s y.2.1 (Nat.lt_of_add_lt_add_left v)) _
        exact Nat.lt_of_lt_of_le top (Nat.le_trans
          (Nat.pow_le_pow_right pos (xp.strict e y.1 g)) (Nat.le_add_right _ _))
    intro u y m mh t
    have mm : 0 < m := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.zero_mul] at t; omega)
    have e : val b p ≤ val b u := by
      have z := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) t
      have j := Nat.lt_of_lt_of_le z (Nat.mul_le_mul_right _ mh)
      rw [Nat.mul_comm b,← Nat.pow_succ] at j
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right h).mp j)
    rcases Nat.eq_or_lt_of_le e with eq|g
    · obtain rfl := unique h a.1 y eq
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt mm)
      rw [val,Nat.succ_mul] at t ⊢
      have := xr.band p a.1 k (by omega) (by omega)
      omega
    exact Nat.lt_of_lt_of_le top (Nat.le_trans
      (Nat.pow_le_pow_right pos (xp.strict u y g)) (mulPos mm))

theorem canonical (h : 2 ≤ b) {x t} (a : Normal b t) (e : val b t = x) : notationAt b x = t :=
  unique h (note h x).1 a ((note h x).2.trans e.symm)

theorem normalOut (h : 2 ≤ b) (l : b ≤ c) (x : Nat) :
    notationAt c (change b c x) = notationAt b x :=
  canonical (Nat.le_trans h l) (raise h l _ (note h x).1).norm rfl

theorem mono (h : 2 ≤ b) (l : b ≤ c) : Increases (change b c) := by
  intro x y v
  exact (raise h l _ (note h x).1).strict _ (note h y).1 (by rw [(note h x).2,(note h y).2]; exact v)

theorem expand (h : 2 ≤ b) (l : b ≤ c) (x : Nat) : x ≤ change b c x := by
  induction x with
  | zero => exact Nat.zero_le _
  | succ x ih => exact Nat.lt_of_le_of_lt ih (mono h l (Nat.lt_succ_self x))

theorem changeZero (h : 2 ≤ b) (c : Nat) : change b c 0 = 0 := by
  unfold change
  rw [canonical h (t:=zero) (x:=0) trivial rfl]
  rfl

theorem evaluate (h : 2 ≤ b) (c e r : Nat) (l : b^e + r < b^(e+1)) :
    change b c (b^e+r) = c^(change b c e) + change b c r := by
  let p := notationAt b e
  let s := notationAt b r
  have v : val b (node p s) = b^e+r := by rw [val,(note h e).2,(note h r).2]
  have a : Normal b (node p s) :=
    ⟨(note h e).1,(note h r).1,by rw [v,(note h e).2]; exact l⟩
  unfold change
  rw [canonical h a v]
  rfl

end Radix

end
end TreeColors
