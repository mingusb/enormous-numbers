import ColorDegree

namespace TreeColors
noncomputable section
namespace Intervals

abbrev Bits := List Bool
abbrev Rel := Bits → Bits → Prop

def answer (R : Rel) (x y : Bits) :=
  ∀ l a r, x = l ++ a::r →
    ∃ u v, y = u ++ a::v ∧ R l u ∧ R r v

def same : Nat → Rel
  | 0 => fun _ _ => True
  | k+1 => fun x y => answer (same k) x y ∧ answer (same k) y x

def pad (x : Bits) : Query.Tape := fun i => x.getD i false

def Enough (n k) := ∀ f, Suite.Allowed n f →
  ∀ x y, same k x y → f (pad x) = f (pad y)

def depth (n) := minimum (Enough n)

end Intervals

def fortyFourthEntry := Intervals.depth fortyThirdEntry

namespace Intervals

theorem reflexive (k) (x) : same k x x := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    have h : answer (same k) x x := fun l b r e => ⟨l,r,e,ih _,ih _⟩
    exact ⟨h,h⟩

def Close (k a b : Nat) := a = b ∨ 2^k ≤ a+1 ∧ 2^k ≤ b+1

theorem cut {w : Bits} {i} (h : i < w.length) :
    ∃ l a r, w = l ++ a::r ∧ l.length = i := by
  refine ⟨w.take i,w[i],w.drop (i+1),?_,by rw [List.length_take,Nat.min_eq_left (by omega)]⟩
  rw [← List.drop_eq_getElem_cons h,List.take_append_drop]

theorem shortLength {k} (ih : ∀ x y, same k x y → Close k x.length y.length)
    {x y : Bits} (e : answer (same k) x y)
    (l : y.length < x.length) : 2^(k+1) ≤ y.length+1 := by
  let i := min (2^k-1) y.length
  have t : 0 < 2^k := Nat.pow_pos (by decide)
  obtain ⟨u,a,v,h,g⟩ := cut (w:=x) (i:=i) (by unfold i;omega)
  obtain ⟨r,s,b,c,d⟩ := e _ _ _ h
  have p := ih _ _ c
  have q := ih _ _ d
  unfold Close at p q
  have X := congrArg List.length h
  have Y := congrArg List.length b
  simp only [List.length_append,List.length_cons] at X Y
  unfold i at g
  rw [Nat.pow_succ]
  omega

theorem lengths (k x y) (e : same k x y) : Close k x.length y.length := by
  induction k generalizing x y with
  | zero => exact .inr ⟨Nat.succ_pos _,Nat.succ_pos _⟩
  | succ k ih =>
    rcases Nat.lt_trichotomy x.length y.length with t|t|t
    · have h := shortLength ih e.2 t
      exact .inr ⟨h,by omega⟩
    · exact .inl t
    have h := shortLength ih e.1 t
    exact .inr ⟨by omega,h⟩

theorem spot {k x y i} (u : answer (same k) x y) (h : i < x.length)
    (l : i+1 < 2^k) : x[i]? = y[i]? := by
  obtain ⟨p,a,q,z,t⟩ := cut h
  obtain ⟨r,s,b,v,_⟩ := u _ _ _ z
  have m := lengths _ _ _ v
  unfold Close at m
  have w : r.length = i := by omega
  rw [z,b,List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  simp [w,t]

theorem common {k x y} (u : same (k+1) x y) :
    Agree (2^k-1) (pad x) (pad y) := by
  intro i l
  simp only [pad,List.getD_eq_getElem?_getD]
  by_cases b : i < x.length
  · rw [spot u.1 b (by omega)]
  by_cases a : i < y.length
  · rw [spot u.2 a (by omega)]
  simp [List.getElem?_eq_none (Nat.le_of_not_gt b),List.getElem?_eq_none (Nat.le_of_not_gt a)]

theorem upper {n k} (h : Suite.horizon n < 2^k) : Enough n (k+1) := by
  intro f g x y e
  exact Suite.universal n _ g _ _ (fun i l => common e i (by omega))

theorem optimum (n) : Enough n (depth n) ∧ ∀ k, Enough n k → depth n ≤ k :=
  minimumSpec (P:=Enough n) ⟨_,upper (k:=Suite.horizon n) Nat.lt_two_pow_self⟩

end Intervals

end
end TreeColors
