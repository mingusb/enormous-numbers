import ColorCensus

/-! One control token, two storage places and a finite ladder of
catalyst levels. Every move consumes and produces fixed multisets.
One may leave a phase early, even if another reaction remains enabled. -/
namespace TreeColors
noncomputable section
namespace Reactor

inductive Mark
  | idle (a b : Nat) (r : Rate)
  | hot (k a b : Nat) (r : Rate)
  | cold (a b : Nat) (r : Rate)
open Mark

def put (k : Nat) (r : Rate) : Rate := fun i => if i = k then r i + 1 else r i
def noneLeft : Rate := fun _ => 0
def start (n : Nat) := idle n 0 (put n noneLeft)

inductive React (n : Nat) : Mark → Mark → Prop
  | release {a b r} : React n (idle a b (put 0 r)) (idle (a+1) b r)
  | activate {k a b r} : k < n → React n (idle a b (put (k+1) r)) (hot k a b r)
  | transfer {k a b r} : React n (hot k (a+1) b r) (hot k a (b+1) (put k r))
  | switch {k a b r} : React n (hot k a b r) (cold a b (put k r))
  | returnOne {a b r} : React n (cold a (b+1) r) (cold (a+1) b r)
  | reset {a b r} : React n (cold a b r) (idle a b r)

def total (n : Nat) := Census.count (React n) (start n)

end Reactor

def seventeenthEntry := Reactor.total sixteenthEntry

namespace Reactor
open Mark

def take (k : Nat) (r : Rate) : Rate := fun i => if i = k then r i - 1 else r i

theorem cancel (k r) : take k (put k r) = r := by
  funext i
  by_cases h : i = k <;> simp [take,put,h]

theorem finite (n) : Census.Finite (React n) := by
  intro x
  cases x with
  | idle a b r =>
    refine ⟨idle (a+1) b (take 0 r) :: (List.range n).map
      (fun k => hot k a b (take (k+1) r)),?_⟩
    intro y e
    cases e with
    | release => rw [cancel]; exact List.mem_cons_self
    | @activate k a b r h =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨k,List.mem_range.mpr h,by rw [cancel]⟩)
  | hot k a b r =>
    refine ⟨[hot k (a-1) (b+1) (put k r),cold a b (put k r)],?_⟩
    intro y e
    cases e <;> simp
  | cold a b r =>
    refine ⟨[cold (a+1) (b-1) r,idle a b r],?_⟩
    intro y e
    cases e <;> simp

def Lower (n : Nat) (x y : Rate) :=
  ∃ i, i < n ∧ x i < y i ∧ ∀ j, i < j → j < n → x j = y j

theorem well (n : Nat) : WellFounded (Lower n) := by
  induction n with
  | zero => exact ⟨fun _ => .intro _ (fun _ ⟨_,t,_⟩ => False.elim (Nat.not_lt_zero _ t))⟩
  | succ n ih =>
    have aux (k) : ∀ y, y n = k → Acc (Lower (n+1)) y := by
      induction k using Nat.strongRecOn with
      | ind k outer =>
        intro y
        induction y using ih.induction with
        | h y inner =>
          intro e
          constructor
          rintro x ⟨i,t,r,v⟩
          by_cases s : i = n
          · subst i
            exact outer (x n) (by omega) x rfl
          exact inner x ⟨i,by omega,r,fun j a b => v j a (by omega)⟩
            ((v n (by omega) (by omega)).trans e)
    exact ⟨fun y => aux _ y rfl⟩

def Above (j : Nat) (r s : Rate) :=
  r j < s j ∧ ∀ l, j < l → r l = s l

theorem drops (k r) : Above k r (put k r) := by
  constructor
  · simp [put]
  intro j h
  simp [put,show j ≠ k by omega]

theorem below {j r s} (h : Above (j+1) r s) : Above (j+1) (put j r) s := by
  constructor
  · simpa [put] using h.1
  intro l g
  simp [put,show l ≠ j by omega,h.2 l g]

theorem stops (n) (r) : ∀ a b, Census.Terminates (React n) (idle a b r) := by
  induction r using (well (n+1)).induction with
  | h r ih =>
    have done (s) (h : Lower (n+1) s r) (a b) : Census.Terminates (React n) (cold a b s) := by
      induction b generalizing a with
      | zero =>
        constructor
        intro y e
        cases e
        exact ih s h a 0
      | succ b u =>
        constructor
        intro y e
        cases e with
        | reset => exact ih s h _ _
        | returnOne => exact u _
    have active (k) (p : k < n) (s) (d : Above (k+1) s r) (a b) :
        Census.Terminates (React n) (hot k a b s) := by
      induction a generalizing s b with
      | zero =>
        constructor
        intro y e
        cases e
        exact done _ ⟨k+1,by omega,(below d).1,fun j g _ => (below d).2 j g⟩ _ _
      | succ a u =>
        constructor
        intro y e
        cases e with
        | transfer => exact u _ (below d) _
        | switch => exact done _ ⟨k+1,by omega,(below d).1,fun j g _ => (below d).2 j g⟩ _ _
    intro a b
    constructor
    intro y e
    cases e with
    | @release _ _ s =>
      exact ih s ⟨0,by omega,(drops _ s).1,fun j l _ => (drops _ s).2 j l⟩ _ _
    | activate h => exact active _ h _ (drops _ _) _ _

end Reactor

end
end TreeColors
