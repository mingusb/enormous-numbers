import ColorMassive

namespace TreeColors
open Classical
noncomputable section
namespace Sand

abbrev Log := Int → Nat
def zero : Log := fun _ => 0
def add (u : Log) (i : Int) : Log := fun j => if j = i then u j + 1 else u j
def hot (m : Nat) (u : Log) (i : Int) :=
  2*u i + 2 ≤ (if i = 0 then 2*m else 0) + u (i-1) + u (i+1)
def quiet (m : Nat) (u : Log) := ∀ i, ¬hot m u i

abbrev Move := Int → Nat → Nat → Prop
inductive Play (m : Nat) (R : Move) : Log → Nat → Nat → Prop
  | stop {u a} : quiet m u → Play m R u a a
  | spill {u i a b c} : hot m u i → R i a b →
      Play m R (add u i) b c → Play m R u a c

def runs : Nat → Nat → Nat → Prop
  | 0,m,b => b = m+1
  | d+1,m,b => Play m (fun i => runs (d - i.natAbs)) zero m b
termination_by d _ _ => d
decreasing_by omega

def floor (m : Nat) := minimum (runs m m)

end Sand

def fortySixthEntry := Sand.floor fortyFifthEntry

namespace Sand

def triangle : Nat → Nat
  | 0 => 0
  | k+1 => triangle k + (k+1)
def cap (m : Nat) (i : Int) := triangle (m-i.natAbs)
def under (m : Nat) (u : Log) := ∀ i, u i ≤ cap m i

theorem balance (m k : Nat) :
    triangle (m-(k+1)) + triangle (m- (k-1)) ≤ 2*triangle (m-k)+1 ∨ k = 0 := by
  by_cases e : k = 0
  · exact .inr e
  left
  by_cases h : k ≤ m
  · rw [show m-(k-1) = m-k+1 by omega,triangle]
    by_cases t : k = m
    · subst k; simp [triangle]
    have g : triangle (m-k) = triangle (m-(k+1)) + (m-k) := by
      conv => lhs; rw [show m-k=m-(k+1)+1 by omega,triangle]
      omega
    omega
  simp [Nat.sub_eq_zero_of_le (show m ≤ k-1 by omega),Nat.sub_eq_zero_of_le
    (show m ≤ k+1 by omega),triangle]

theorem stable (m) : quiet m (cap m) := by
  intro i
  unfold hot cap
  have s := balance m i.natAbs
  split
  next e =>
    subst i
    simp only [Int.natAbs_zero,Nat.sub_zero,Int.zero_sub,Int.natAbs_neg,
      Int.zero_add,Int.natAbs_one]
    cases m with
    | zero => decide
    | succ m => rw [triangle,Nat.add_sub_cancel];omega
  next e =>
    rcases (show i < 0 ∨ 0 < i by omega) with h|h
    · rw [show (i-1).natAbs=i.natAbs+1 by omega,
        show (i+1).natAbs=i.natAbs-1 by omega]
      omega
    rw [show (i+1).natAbs=i.natAbs+1 by omega,
      show (i-1).natAbs=i.natAbs-1 by omega]
    omega

variable {u : Log} {m : Nat} {i : Int}

theorem room (v : under m u) (h : hot m u i) : u i < cap m i := by
  have a := v (i-1)
  have b := v (i+1)
  have t := stable m i
  unfold hot at h t
  omega

theorem preserve (v : under m u) (h : hot m u i) : under m (add u i) := by
  intro j
  by_cases e : j = i
  · subst j
    simpa only [add,ite_true] using (show u i + 1 ≤ cap m i from room v h)
  simpa only [add,ite_eq_right e] using v j

def sites (m : Nat) := (List.range (2*m+1)).map (fun x : Nat => (x : Int) - (m : Int))
def budget (m : Nat) (u : Log) : List Int → Nat
  | [] => 0
  | i::l => cap m i - u i + budget m u l

theorem spend (v : under m u) (h : hot m u i) (l) :
    budget m (add u i) l ≤ budget m u l ∧ (i ∈ l → budget m (add u i) l < budget m u l) := by
  induction l with
  | nil => simp [budget]
  | cons j l ih =>
    rw [budget,budget,List.mem_cons]
    by_cases e : j = i
    · subst j
      have g := room v h
      have t : add u i i = u i + 1 := by simp [add]
      omega
    rw [show add u i j = u j by simp [add,e]]
    exact ⟨Nat.add_le_add_left ih.1 _,fun w =>
      Nat.add_lt_add_left (ih.2 (w.resolve_left (Ne.symm e))) _⟩

theorem tick (v : under m u) (h : hot m u i) :
    budget m (add u i) (sites m) < budget m u (sites m) := by
  apply (spend v h _).2
  have t : i.natAbs < m := by
    have g := room v h
    apply Classical.byContradiction
    intro w
    simp [cap,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt w),triangle] at g
  exact List.mem_map.mpr ⟨(i+m).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem legal {R : Move} (e : ∀ i a, ∃ b, R i a b) (v : under m u) (a) :
    ∃ b, Play m R u a b := by
  generalize ht : budget m u (sites m) = t
  induction t using Nat.strongRecOn generalizing u a with
  | ind t ih =>
    by_cases h : quiet m u
    · exact ⟨a,.stop h⟩
    obtain ⟨i,f⟩ := Classical.not_forall.mp h
    have g := Classical.not_not.mp f
    obtain ⟨b,r⟩ := e i a
    obtain ⟨c,q⟩ := ih _ (ht ▸ tick v g) (preserve v g) b rfl
    exact ⟨c,.spill g r q⟩

theorem done (d m) : ∃ b, runs d m b := by
  induction d using Nat.strongRecOn generalizing m with
  | ind d ih =>
    cases d with
    | zero => exact ⟨m+1,by rw [runs]⟩
    | succ d =>
      simp only [runs]
      exact legal (fun i a => ih _ (by omega : d - i.natAbs < d+1) a)
        (fun _ => Nat.zero_le _) _

theorem achieved (m) : runs m m (floor m) := (minimumSpec (done m m)).1

end Sand

end
end TreeColors
