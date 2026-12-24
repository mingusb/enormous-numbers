import TreeBump
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

def Fits (c d : Mem) (b e : Nat) := ∀ i, b ≤ i → i < e → d i ≤ c i
def Same (u v : Mem) (b e : Nat) := ∀ i, b ≤ i → i < e → u i = v i
def EqualOff (u v : Mem) (b e : Nat) := ∀ i, i < b ∨ e ≤ i → u i = v i
def room (c d : Mem) (b : Nat) : Nat → Nat
 | 0 => 0
 | e+1 => if b ≤ e then room c d b e * (c e+1) + (c e-d e) else 0

variable {c d f g t : Mem} {b e : Nat}

theorem sameRoom (a : Same c f b e) (h : Same d g b e) : room c d b e = room f g b e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [room,room]; split
    · rename_i ok
      rw [a e ok (Nat.lt_succ_self _),h e ok (Nat.lt_succ_self _)]
      rw [ih (fun i lo hi => a _ lo (by omega)) (fun i lo hi => h _ lo (by omega))]
    · rfl

theorem emptyRoom (c d : Mem) (b : Nat) : room c d b b = 0 := by
  cases b <;> simp [room] <;> omega
theorem roomMax (c d f : Mem) (h : ∀ i, b ≤ i → i < e → f i = 0) :
    room c d b e ≤ room c f b e := by
  induction e with
  | zero => exact Nat.le_refl _
  | succ e ih =>
    rw [room,room]; split
    · rename_i ok
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (ih (fun i lo hi => h _ lo (by omega))))
        (by rw [h e ok (Nat.lt_succ_self _)]; omega)
    · exact Nat.le_refl _

theorem digitUnique {x y u v n : Nat} (hu : u ≤ n) (hv : v ≤ n)
    (a : x*(n+1)+(n-u) = y*(n+1)+(n-v)) : x=y ∧ u=v := by
  have p := congrArg (fun z => z%(n+1)) a
  rw [Nat.add_comm, Nat.add_mul_mod_self_right,Nat.add_comm (y*(n+1)),
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at p
  exact ⟨Nat.mul_right_cancel (m:=n+1) (by omega) (by omega),by omega⟩

theorem uniqueRoom (u : Fits c d b e) (v : Fits c g b e)
    (eq : room c d b e = room c g b e) : Same d g b e := by
  induction e with
  | zero => intro i lo hi; omega
  | succ e ih =>
    intro i lo hi
    have q : b ≤ e := by omega
    rw [room,room,ite_eq_left q,ite_eq_left q] at eq
    have ht := digitUnique (u e q (by omega)) (v e q (by omega)) eq
    by_cases k : i=e
    · subst i; exact ht.2
    · exact ih (fun j l r => u _ l (by omega)) (fun j l r => v _ l (by omega))
        ht.1 i lo (by omega)

theorem dig_put (f : Mem) (i v : Nat) : dig (putD f i v) i = v := by
  exact wr_read _ _ _
theorem dig_keep (f : Mem) (i v j : Nat) (h : j ≠ i) : dig (putD f i v) j = dig f j :=
  wr_other (show 2*j ≠ 2*i by omega) _ _
theorem cap_put (f : Mem) (i v : Nat) : cap (putD f i v) = cap f := by
  funext j; exact wr_other (show 2*j+1 ≠ 2*i by omega) _ _
theorem dig_init (f : Mem) (i v : Nat) : dig (enterCell f i v) i = 0 := by
  unfold dig enterCell
  rw [wr_other (show 2*i ≠ 2*i+1 by omega),wr_read]
theorem cap_init (f : Mem) (i v : Nat) : cap (enterCell f i v) i = v := wr_read _ _ _
theorem dig_else (f : Mem) (i v j : Nat) (h : j ≠ i) : dig (enterCell f i v) j = dig f j := by
  unfold dig enterCell
  rw [wr_other (show 2*j ≠ 2*i+1 by omega),wr_other (show 2*j ≠ 2*i by omega)]
theorem cap_else (f : Mem) (i v j : Nat) (h : j ≠ i) : cap (enterCell f i v) j = cap f j := by
  unfold cap enterCell
  rw [wr_other (show 2*j+1 ≠ 2*i+1 by omega),wr_other (show 2*j+1 ≠ 2*i by omega)]

abbrev count (f : Mem) := room (cap f) (dig f)
theorem putBefore (f : Mem) (b i v : Nat) : count (putD f i v) b i = count f b i :=
  sameRoom (fun _ _ _ => congrFun (cap_put _ _ _) _)
    (fun j _ hj => dig_keep _ _ _ j (by omega))

structure Change (f g : Mem) (b e : Nat) (skip : Bool) : Prop where
  capacities : cap g = cap f
  outside : EqualOff (dig g) (dig f) b e
  fits : Fits (cap g) (dig g) b e
  progress : if skip then count f b e = 0 else count f b e = count g b e + 1

theorem Change.zero (f : Mem) (b : Nat) : Change f f b b true :=
  ⟨rfl,fun _ _ => rfl,fun _ l h => by omega,emptyRoom _ _ _⟩

theorem Change.increase (h : Fits (cap f) (dig f) b (e+1))
    (le : b ≤ e) (a : dig f e < cap f e) :
    Change f (putD f e (dig f e+1)) b (e+1) false := by
  refine ⟨cap_put _ _ _,fun j r => dig_keep _ _ _ j (by omega),?_,?_⟩
  · intro j lo hi
    rw [cap_put]
    by_cases eq : j=e
    · subst j; rw [dig_put]; exact a
    rw [dig_keep _ _ _ _ eq]
    exact h _ lo hi
  · change count f b (e+1) = count _ b (e+1)+1
    have eq := putBefore f b e (dig f e+1)
    unfold count at eq ⊢
    rw [room,room,ite_eq_left le,ite_eq_left le,eq,cap_put,dig_put]
    omega

theorem Change.carry {s : Bool} (le : b ≤ e) (a : dig f e = cap f e)
    (prev : Change (putD f e 0) g b e s) : Change f g b (e+1) s := by
  have same := prev.capacities.trans (cap_put _ _ _)
  have endZero := (prev.outside e (.inr (Nat.le_refl _))).trans (dig_put _ _ _)
  refine ⟨same,fun i hi => (prev.outside i (by omega)).trans (dig_keep _ _ _ _ (by omega)),?_,?_⟩
  · intro i lo hi
    by_cases j : i=e
    · subst i; rw [endZero]; exact Nat.zero_le _
    exact prev.fits i lo (by omega)
  · have p := prev.progress
    rw [putBefore] at p
    cases s
    · change count f b e = count g b e + 1 at p
      change count f b (e+1) = count g b (e+1) + 1
      unfold count at *
      rw [room,room,ite_eq_left le,ite_eq_left le,p,a,endZero,same,Nat.succ_mul]
      omega
    · change count f b e = 0 at p
      change count f b (e+1) = 0
      unfold count at *
      rw [room,ite_eq_left le,p,a]; simp

end Ops
#print axioms Ops.uniqueRoom
#print axioms Ops.Change.increase
#print axioms Ops.Change.carry

end TreeTape
