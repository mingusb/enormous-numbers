import ColorRefine

namespace TreeColors
noncomputable section
namespace Series

/-- Exponents of the nonzero terms of F. -/
def mark : Nat → Nat
  | 0 => 1
  | i+1 => Vectors.finish (i+1) ((i+2)*mark i)

/-- Coefficient of X^k in F^d, counted as ordered choices. -/
def ways : Nat → Rate
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => fun k => ((List.range (k+1)).map fun i =>
      if mark i ≤ k then ways d (k-mark i) else 0).sum

abbrev Term := Nat × Nat

def part (m : Term) (k : Nat) :=
  if m.1 ≤ k then ways m.2 (k-m.1) else 0

def coeff (p : List Term) (c : Term → Int) (k : Nat) :=
  (p.map fun m => c m * (part m k : Int)).sum

def Fits (n : Nat) (p : List Term) (c : Term → Int) :=
  p.Nodup ∧ p.length ≤ n+1 ∧ (∃ m ∈ p, m.1 = 0) ∧
  ∀ m ∈ p, m.2 ≤ n ∧ c m ≠ 0

def Silent (n t : Nat) :=
  ∃ p c, Fits n p c ∧ ∀ k < t, coeff p c k = 0

def order (n) := peak (Silent n)

end Series

def thirtyNinthEntry := Series.order thirtyEighthEntry

namespace Series

theorem gaps (i) : (i+2)*mark i < mark (i+1) := Vectors.further _ _

theorem growing : Increases mark := by
  apply increasesOfStep
  exact fun i => Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) (gaps i)

theorem index (i) : i < mark i := by
  induction i with
  | zero => exact Nat.lt_succ_self _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (growing (Nat.lt_succ_self i))

theorem zeroList {A B : Type} [Add B] [OfNat B 0] (z : (0:B)+0 = 0)
    (f : A → B) (l : List A) (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,h a List.mem_cons_self,
      ih (fun x e => h x (List.mem_cons_of_mem _ e)),z]

theorem single {A B : Type} [Add B] [OfNat B 0] (z : ∀ b : B, 0+b=b) (w : ∀ b : B, b+0=b)
    (f : A → B) (l : List A) (a : A) (u : l.Nodup) (v : a ∈ l)
    (h : ∀ x ∈ l, x ≠ a → f x = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨e,t⟩ := List.nodup_cons.mp u
    rw [List.map_cons,List.sum_cons]
    by_cases g : b = a
    · subst b
      rw [zeroList (z 0) f l (fun x k => h x (List.mem_cons_of_mem _ k)
        (by intro r;subst x;exact e k)),w]
    · rw [h b List.mem_cons_self g,z]
      exact ih t ((List.mem_cons.mp v).resolve_left (Ne.symm g))
        (fun x k => h x (List.mem_cons_of_mem _ k))

theorem noWays {i d k} (a : d * mark i < k) (b : k < mark (i+1)) :
    ways d k = 0 := by
  induction d generalizing k with
  | zero => simp only [ways,ite_eq_right (by omega : k ≠ 0)]
  | succ d ih =>
    simp only [ways]
    apply zeroList (Nat.zero_add _)
    intro r _
    by_cases u : mark r ≤ k
    · rw [ite_eq_left u]
      have l : r ≤ i := Nat.le_of_not_gt (fun t =>
        Nat.not_le_of_gt (Nat.lt_of_le_of_lt u b) (Ramsey.weak growing t))
      have e := Ramsey.weak growing l
      rw [Nat.succ_mul] at a
      exact ih (by omega) (by omega)
    rw [ite_eq_right u]

theorem leading {i d} (e : d * mark i < mark (i+1)) : ways d (d * mark i) = 1 := by
  induction d with
  | zero => simp [ways]
  | succ d ih =>
    rw [Nat.succ_mul] at *
    have v := index i
    simp only [ways]
    rw [single Nat.zero_add Nat.add_zero _ _ i List.nodup_range
      (List.mem_range.mpr (by omega))]
    · simp [ih (by omega)]
    intro x _ p
    by_cases u : mark x ≤ d*mark i + mark i
    · rw [ite_eq_left u]
      have l : x < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt (fun t =>
        Nat.not_le_of_gt (Nat.lt_of_le_of_lt u e) (Ramsey.weak growing t))) p
      have t := growing l
      exact noWays (i:=i) (by omega) (by omega)
    rw [ite_eq_right u]

end Series

end
end TreeColors
