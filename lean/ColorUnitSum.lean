import ColorWindows

namespace TreeColors
open Classical
noncomputable section
namespace Reciprocals

def total (f : Rate) : Rate
  | 0 => 0
  | k+1 => total f k + f k

def fits (k Q : Nat) (x X : Rate) :=
  0 < Q ∧ (∀ i, i < k → x i*X i = Q) ∧
  (∀ i j, i ≤ j → j < k → x i ≤ x j) ∧ total X k < Q
def close (k m : Nat) :=
  ∃ Q x X, fits k Q x X ∧ m*(Q-total X k) ≤ Q
def best (k) := peak (close k)
def cost (n) := best (Signals.time n)
end Reciprocals

def sixtyEighthEntry := Reciprocals.cost sixtySeventhEntry

namespace Reciprocals
theorem trim {l : List Nat} {x} (h : x ∈ l) :
    ∃ r : List Nat, l.length = r.length+1 ∧ l.sum = x+r.sum ∧ l.prod = x*r.prod ∧
    (∀ y, y ∈ l → y ≠ x → y ∈ r) := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  refine ⟨s++t,?_,?_,?_,?_⟩
  · simp [Nat.add_assoc]
  · simp [Nat.add_left_comm]
  · simp [Nat.mul_left_comm]
  intro y a b
  simp [b] at a
  simpa

theorem small {l : List Nat} {d} (u : ∀ a ∈ l, a ≤ d) : l.prod ≤ d^l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm _ d]
    exact Nat.mul_le_mul (u _ List.mem_cons_self) (ih (fun _ p => u _ (List.mem_cons_of_mem _ p)))

theorem low {l : List Nat} {d} (u : ∀ a ∈ l, d < a) : l.length*(d+1) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm a]
    exact Nat.add_le_add (ih (fun _ p => u _ (List.mem_cons_of_mem _ p))) (u _ List.mem_cons_self)

theorem average {l : List Nat} {d} (p : l.sum ≤ l.length*d) : l.prod ≤ d^l.length := by
  generalize e : l.length = k at *
  induction k using Nat.strongRecOn generalizing l with
  | ind k ih =>
    by_cases h : ∀ a ∈ l, a ≤ d
    · rw [← e];exact small h
    obtain ⟨a,f⟩ := Classical.not_forall.mp h
    obtain ⟨b,s⟩ := Classical.not_imp.mp f
    have w : ∃ y ∈ l, y ≤ d := by
      by_cases v : ∃ y ∈ l, y ≤ d
      · exact v
      have g := low (l:=l) (d:=d) (fun y t => Nat.lt_of_not_ge (fun z => v ⟨_,t,z⟩))
      have x := List.length_pos_of_mem b
      rw [e,Nat.mul_add,Nat.mul_one] at g
      omega
    obtain ⟨y,g,t⟩ := w
    obtain ⟨r,h1,h2,h3,h4⟩ := trim b
    obtain ⟨m,v1,v2,v3,_⟩ := trim (h4 y g (by omega))
    have u : ((a+y-d)::m).sum ≤ (m.length+1)*d := by
      rw [List.sum_cons]
      rw [show k = m.length+1+1 by omega,Nat.succ_mul (m.length+1)] at p
      omega
    have j := ih _ (by omega : m.length+1 < k) (l:=((a+y-d)::m)) rfl u
    have q : a*y ≤ d*(a+y-d) := by
      obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show d ≤ a by omega)
      obtain ⟨j,b⟩ := Nat.exists_eq_add_of_le t
      rw [show a+y-d = i+y by omega,e,b]
      have := Nat.zero_le (i*j)
      grind
    rw [List.prod_cons] at j
    rw [h3,v3,← Nat.mul_assoc,show k = m.length+1+1 by omega,Nat.pow_succ,Nat.mul_comm _ d]
    exact Nat.le_trans (Nat.mul_le_mul_right _ q)
      (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ j)

def mul (f g : Rate) : Rate := fun i => f i * g i
def prod (f : Rate) : Rate
  | 0 => 1
  | k+1 => prod f k * f k

theorem balance {a b x : Rate} {k}
    (u : ∀ j, j ≤ k → total a j ≤ total b j)
    (h : ∀ i j, i ≤ j → j < k → x i ≤ x j)
    (z) (c : ∀ i, i < k → x i ≤ z) :
    total (mul x b) k + z*total a k ≤ total (mul x a) k + z*total b k := by
  induction k generalizing z with
  | zero => simp [total]
  | succ k ih =>
    have f := ih (fun _ l => u _ (by omega)) (fun _ _ v g => h _ _ v (by omega))
      (x k) (fun _ l => h _ _ (by omega) (by omega))
    have t := u (k+1) (Nat.le_refl _)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (c k (by omega))
    have p := Nat.mul_le_mul_left i t
    rw [total,total] at p
    simp only [total,mul,Nat.mul_add,Nat.add_mul] at p ⊢
    omega

theorem weighted {a b x : Rate} {k}
    (u : ∀ j, j < k → total a j ≤ total b j) (p : total b k ≤ total a k)
    (h : ∀ i j, i ≤ j → j < k → x i ≤ x j) :
    total (mul x b) k ≤ total (mul x a) k := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k =>
    have q := balance (k:=k) (x:=x) (fun _ v => u _ (by omega))
      (fun i j l w => h i j l (by omega)) (x k) (fun _ v => h _ _ (by omega) (by omega))
    have t := Nat.mul_le_mul_left (x k) p
    simp only [total,mul,Nat.mul_add] at t ⊢
    omega

theorem stats (a : Rate) (k) :
    ((List.range k).map a).sum = total a k ∧ ((List.range k).map a).prod = prod a k := by
  induction k with
  | zero => simp [prod,total]
  | succ k ih => simp [List.range_succ,ih,total,prod]

theorem means {a : Rate} {d k} (h : total a k ≤ k*d) : prod a k ≤ d^k := by
  obtain ⟨u,v⟩ := stats a k
  have r := average (l:=(List.range k).map a) (d:=d) (by simpa [u])
  simpa [v] using r

def unit (d : Nat) : Rate := fun _ => d

theorem scaled (x : Rate) (d k) : total (mul x (unit d)) k = total x k*d := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,total,Nat.add_mul];rfl

theorem costed {a X : Rate} {k Q} (s : ∀ j, j < k → a j*X j = Q) :
    total (mul a X) k = k*Q ∧ prod a k * prod X k = Q^k := by
  induction k with
  | zero => simp [prod,total]
  | succ k ih =>
    obtain ⟨v,p⟩ := ih (fun j l => s _ (by omega))
    have y := s k (by omega)
    constructor
    · rw [total,v,Nat.succ_mul,mul,y]
    rw [prod,prod,Nat.pow_succ,← p,← y]
    ac_rfl

theorem distribute (a X k) : prod (mul a X) k = prod a k * prod X k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod,prod,prod,ih,mul];ac_rfl

theorem exchange {x y X Y : Rate} {k Q D}
    (f : fits k Q x X) (g : fits k D y Y)
    (h : ∀ i, i < k → total X i*D ≤ total Y i*Q)
    (r : total Y k*Q ≤ total X k*D) :
    prod x k ≤ prod y k := by
  obtain ⟨p,u,c,_⟩ := f
  obtain ⟨b,v,_⟩ := g
  have q := weighted (a:=mul X (unit D)) (b:=mul Y (unit Q))
    (fun i t => by rw [scaled,scaled];exact h i t) (by rw [scaled,scaled];exact r) c
  have e (H : Rate) (d : Nat) : mul x (mul H (unit d)) = mul (mul x H) (unit d) := by
    funext i
    simp only [mul,Nat.mul_assoc]
  rw [e,e,scaled,scaled,(costed u).1,Nat.mul_right_comm] at q
  have z := means (Nat.le_of_mul_le_mul_right q p)
  rw [distribute,← (costed v).2] at z
  have a := Nat.pow_pos b (n:=k)
  rw [← (costed v).2] at a
  have j : 0 < prod Y k := by
    by_cases t : prod Y k = 0
    · rw [t,Nat.mul_zero] at a;omega
    omega
  exact Nat.le_of_mul_le_mul_right z j

theorem divides {k Q x X} (h : fits k Q x X) :
    Q ∣ prod x k * total X k := by
  have q := h.2.1
  clear h
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,prod,Nat.mul_add, Nat.mul_right_comm (prod x k) (x k) (total X k),
      Nat.mul_assoc (prod x k) (x k) (X k),q k (by omega)]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd (ih (fun _ a => q _ (by omega))) _)
      (Nat.dvd_mul_left ..)

theorem gap {k Q x X} (h : fits k Q x X) :
    Q ≤ prod x k * (Q-total X k) := by
  have p : 0 < prod x k := by
    have v := Nat.pow_pos h.1 (n:=k)
    rw [← (costed h.2.1).2] at v
    by_cases e : prod x k = 0
    · rw [e,Nat.zero_mul] at v;omega
    omega
  apply Nat.le_of_dvd (Nat.mul_pos p (Nat.sub_pos_of_lt h.2.2.2))
  rw [Nat.mul_sub]
  exact Nat.dvd_sub (Nat.dvd_mul_left ..) (divides h)

end Reciprocals

end
end TreeColors
