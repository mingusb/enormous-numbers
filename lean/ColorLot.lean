import ColorWordSpace

/-! Exact counts of ordered independent samples, with replacement. -/
namespace TreeColors
open Classical
noncomputable section
namespace Lot

variable {A : Type}

def sum (s : List A) (f : A → Nat) := (s.map f).sum
def tally (D : List A) (p : A → Prop) := sum D (fun x => if p x then 1 else 0)
def mass (D : List A) : Nat → (List A → Prop) → Nat
  | 0,P => if P [] then 1 else 0
  | n+1,P => sum D (fun x => mass D n (fun l => P (x::l)))

theorem sumStep (x : A) (l) (f : A → Nat) : sum (x::l) f = f x + sum l f :=
  List.sum_cons

theorem sumMono {f g : A → Nat} (h : ∀ x, f x ≤ g x) (l) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => rw [sumStep,sumStep]; exact Nat.add_le_add (h x) ih

theorem sumAdd (f g : A → Nat) (l) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sumStep,sumStep,sumStep,ih]; omega

theorem sumMul (f : A → Nat) (l) (k : Nat) :
    sum l (fun x => f x * k) = sum l f * k := by
  induction l with
  | nil => change 0 = 0*k; rw [Nat.zero_mul]
  | cons x l ih => rw [sumStep,sumStep,ih,Nat.add_mul]

variable {D : List A} {P Q : List A → Prop}

theorem mono (u : ∀ l, P l → Q l) (n) : mass D n P ≤ mass D n Q := by
  induction n generalizing P Q with
  | zero => simp only [mass]; split <;> split <;> first | omega | contradiction | grind
  | succ n ih => rw [mass,mass]; exact sumMono (fun _ => ih (fun _ => u _)) _

theorem unionBound (D : List A) (n) (P Q : List A → Prop) :
    mass D n (fun s => P s ∨ Q s) ≤ mass D n P + mass D n Q := by
  induction n generalizing P Q with
  | zero => simp only [mass]; split <;> split <;> split <;> grind
  | succ n ih =>
    rw [mass,mass,mass,← sumAdd]
    exact sumMono (fun _ => ih _ _) _

theorem never (D : List A) (k) : mass D k (fun _ => False) = 0 := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass]
    simp only [ih]
    clear ih
    induction D with
    | nil => rfl
    | cons x l t => rw [sumStep,t]

theorem product (D : List A) (p : A → Prop) (k : Nat) :
    mass D k (fun l => ∀ x ∈ l, p x) = (tally D p)^k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass,Nat.pow_succ,Nat.mul_comm,tally,← sumMul]
    apply congrArg (sum D)
    funext x
    by_cases h : p x
    · rw [show (fun l => ∀ y ∈ x::l, p y) = (fun l => ∀ y ∈ l, p y) by
        funext; simp [h], ih,ite_eq_left h,Nat.one_mul]; rfl
    rw [show (fun l => ∀ y ∈ x::l, p y) = (fun _ : List A => False) by
      funext; simp [h],never,ite_eq_right h,Nat.zero_mul]

theorem total (D : List A) : tally D (fun _ => True) = D.length := by
  unfold tally
  induction D with
  | nil => rfl
  | cons x l ih => rw [sumStep,ih]; simp [Nat.add_comm]

theorem miss {x : A} (h : x ∈ D) : tally D (fun y => y ≠ x) < D.length := by
  induction D with
  | nil => cases h
  | cons y l ih =>
    unfold tally
    rw [sumStep,List.length_cons]
    by_cases p : y = x
    · rw [ite_eq_right (fun e => e p),Nat.zero_add]
      apply Nat.lt_succ_of_le
      rw [← total l]
      exact sumMono (fun _ => by simp; split <;> omega) _
    have v := ih ((List.mem_cons.mp h).resolve_left (Ne.symm p))
    unfold tally at v
    rw [ite_eq_left p,Nat.add_comm]
    exact Nat.succ_lt_succ v

def Incomplete (l s : List A) := ∃ x ∈ l, x ∉ s

theorem missed (D : List A) (k) :
    mass D k (Incomplete D) ≤ D.length*(D.length-1)^k := by
  suffices ∀ l : List A, l ⊆ D → mass D k (Incomplete l) ≤ l.length*(D.length-1)^k
    from this D (fun _ => id)
  intro l
  induction l with
  | nil =>
    intro _
    rw [show Incomplete ([] : List A) = (fun _ => False) by funext; simp [Incomplete],
      never,List.length_nil,Nat.zero_mul]; exact Nat.le_refl _
  | cons x l ih =>
    intro h
    have a := ih (fun _ e => h (List.mem_cons_of_mem _ e))
    let P := fun s : List A => ∀ y ∈ s, y ≠ x
    have b : mass D k P ≤ (D.length-1)^k := by
      unfold P
      rw [product]
      exact Nat.pow_le_pow_left (by have := miss (h List.mem_cons_self); omega) _
    have c : ∀ s, Incomplete (x::l) s → Incomplete l s ∨ P s := by
      rintro s ⟨y,o,no⟩
      rcases List.mem_cons.mp o with rfl|e
      · exact .inr (fun _ t r => no (r ▸ t))
      exact .inl ⟨y,e,no⟩
    rw [List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (mono c k) (Nat.le_trans (unionBound D k _ _) (Nat.add_le_add a b))

theorem decay (N k : Nat) : (N+1+k)*N^k ≤ (N+1)*(N+1)^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have u : (N+1+(k+1))*N ≤ (N+1+k)*(N+1) := by
      rw [← Nat.add_assoc,Nat.succ_mul,Nat.mul_succ]; omega
    have q := Nat.mul_le_mul_right (N^k) u
    have v := Nat.mul_le_mul_right (N+1) ih
    rw [Nat.mul_assoc,Nat.mul_comm N (N^k),Nat.mul_assoc,Nat.mul_comm (N+1) (N^k)] at q
    rw [Nat.mul_assoc,Nat.mul_assoc (N+1) _ (N+1)] at v
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.le_trans q v

end Lot

end
end TreeColors
