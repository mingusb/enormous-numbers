import ColorAbelian

namespace TreeColors
noncomputable section
namespace Abelian
variable {a r : Nat}
def times (a r : Nat) (x : Cyc a) : Cyc a :=
  ⟨2^r*x.val % 2^a,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
def high (h : r < a) : Cyc a :=
  ⟨2^(a-1),Nat.pow_lt_pow_right (by decide) (by omega)⟩

def Special (a r : Nat) (x : Cyc a) :=
  plus x x = nilAt a ∧ ∃ z, times a r z = x

theorem doubleSize (a : Nat) (p : 0 < a) : 2^(a-1) + 2^(a-1) = 2^a := by
  rw [← Nat.mul_two,← Nat.pow_succ,show (a-1).succ=a by omega]

theorem specialZero (a r) : Special a r (nilAt a) :=
  ⟨zeroSum _,nilAt _,Fin.ext (by simp [times,nilAt])⟩

theorem specialHigh (h : r < a) : Special a r (high h) := by
  constructor
  · apply Fin.ext
    change (2^(a-1) + 2^(a-1)) % 2^a = 0
    rw [doubleSize a (by omega),Nat.mod_self]
  let z : Cyc a := ⟨2^(a-1-r),Nat.pow_lt_pow_right (by decide) (by omega)⟩
  refine ⟨z,?_⟩
  apply Fin.ext
  change 2^r * 2^(a-1-r) % 2^a = 2^(a-1)
  rw [← Nat.pow_add,show r+(a-1-r)=a-1 by omega,Nat.mod_eq_of_lt (show 2^(a-1) < 2^a from (high h).isLt)]

theorem casesSpecial {x : Cyc a} (q : Special a r x) :
    x = nilAt a ∨ ∃ h : r < a, x = high h := by
  have m : (x.val+x.val) % 2^a = 0 := congrArg Fin.val q.1
  by_cases b : x.val+x.val < 2^a
  · rw [Nat.mod_eq_of_lt b] at m
    exact .inl (Fin.ext (show x.val = 0 by omega))
  by_cases y : r < a
  · have t := x.isLt
    have u := doubleSize a (by omega)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at m
    exact .inr ⟨y,Fin.ext (show x.val = 2^(a-1) by omega)⟩
  obtain ⟨z,e⟩ := q.2
  exact .inl (e.symm.trans (Fin.ext (Nat.mod_eq_zero_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (Nat.le_of_not_gt y)) _))))

theorem next (a r : Nat) (x : Cyc a) :
    times a (r+1) x = plus (times a r x) (times a r x) := by
  apply Fin.ext
  change 2^(r+1) * x.val % 2^a = (2^r*x.val%2^a+2^r*x.val%2^a)%2^a
  rw [← Nat.add_mod,Nat.pow_succ,Nat.mul_two,Nat.add_mul]

def scale : (s : Shape) → Nat → space s → space s
  | [],_,_ => ()
  | a::s,r,(x,u) => (times a r x, scale s r u)
def Torsion (s : Shape) (r : Nat) (x : space s) :=
  add s x x = origin s ∧ ∃ y, scale s r y = x

theorem split (a s r x y) :
    Torsion (a::s) r (x,y) ↔ Special a r x ∧ Torsion s r y := by
  constructor
  · rintro ⟨e,⟨b,z⟩,t⟩
    exact ⟨⟨congrArg Prod.fst e,b,congrArg Prod.fst t⟩,
      congrArg Prod.snd e,z,congrArg Prod.snd t⟩
  rintro ⟨⟨u,b,e⟩,v,z,t⟩
  exact ⟨Prod.ext u v,(b,z),Prod.ext e t⟩

theorem base (s) (x : space s) : scale s 0 x = x := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨x,y⟩ := x
    exact Prod.ext (Fin.ext (show 2^0*x.val % 2^a = x.val by
      rw [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt x.isLt])) (ih y)

theorem step (s r) (x : space s) :
    scale s (r+1) x = add s (scale s r x) (scale s r x) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨x,y⟩ := x
    exact Prod.ext (next a r x) (ih y)

theorem preserve {s t} {f : space s → space t} (z : f (origin s) = origin t)
    (h : ∀ x y, f (add s x y) = add t (f x) (f y)) {x} (u : Torsion s r x) :
    Torsion t r (f x) := by
  obtain ⟨a,y,e⟩ := u
  refine ⟨by rw [← h,a,z],f y,?_⟩
  rw [← e]
  clear e
  induction r with
  | zero => rw [base,base]
  | succ r ih => rw [step,step,ih,← h]

end Abelian

end
end TreeColors
