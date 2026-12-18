import ReturnPatterns

namespace ReturnLaw

def tosses (ns : List Nat) : Nat := (ns.map fun n => 2*n).sum
def savings (ns : List Nat) : Nat := (ns.map ones).sum
def cost (ns : List Nat) : Nat := (ns.map fun n => 2*n - ones n).sum

theorem account (ns : List Nat) : tosses ns = savings ns + cost ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change 2*n + tosses ns = ones n + savings ns + (2*n - ones n + cost ns)
    have := digitLimit n
    omega

theorem fullSize (ns : List Nat) : (pool ns).length = 2^tosses ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [pool, gridLength _ _ (pool ns).length (by simp), wordsLength, ih, ← Nat.pow_add]
    rfl

theorem divisible (ns : List Nat) (t : Ticket) :
    2^savings ns ∣ hits (pool ns) (fun x => decide (x = t)) := by
  induction ns generalizing t with
  | nil => exact Nat.one_dvd _
  | cons n ns ih =>
    cases t with
    | nil =>
      rw [hitsNone]
      · exact Nat.dvd_zero _
      · intro x hx e; rw [of_decide_eq_true e] at hx; simp [pool] at hx
    | cons r t =>
      let q := fun x => decide (x = r :: t)
      let p := fun w => decide (report n w = r)
      let m := hits (pool ns) (fun x => decide (x = t))
      have h : ∀ w ∈ words (2*n), hits ((pool ns).map (report n w :: ·)) q =
          if p w then m else 0 := by
        intro w _
        rw [hitsMap]
        by_cases e : report n w = r
        · simp [p, e, q, m, Function.comp_def]
        · rw [ite_eq_right (by simp [p, e])]
          exact hitsNone (by simp [q, e])
      change 2^(ones n + savings ns) ∣ hits _ q
      rw [pool, grid _ _ q p m h, Nat.pow_add]
      exact Nat.mul_dvd_mul (multiplicity n r) (ih t)

def lastHome (w : Tape) : Bool := w.getLast?.getD true
def allHome (t : Ticket) : Bool := t.all lastHome

theorem lastReturn (n : Nat) (w : Tape) (hw : w.length = 2*n) :
    lastHome (report n w) = decide (heads w = n) := by
  cases n with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero hw
    rw [this]; rfl
  | succ n =>
    simp [lastHome, report, List.range_succ, home, List.take_of_length_le (Nat.le_of_eq hw)]

theorem finalStep (n : Nat) (ns : List Nat) :
    hits (pool (n::ns)) allHome = central n * hits (pool ns) allHome := by
  let p := fun w => decide (heads w = n)
  have h : ∀ w ∈ words (2*n), hits ((pool ns).map (report n w :: ·)) allHome =
      if p w then hits (pool ns) allHome else 0 := by
    intro w hw
    rw [hitsMap]
    have e := lastReturn n w (tapeLength hw)
    cases b : p w with
    | false =>
      exact hitsNone (by simp [allHome, e, show decide (heads w = n) = false from b])
    | true =>
      exact hitsCongr fun t _ => by simp only [Function.comp_apply, allHome,
        List.all_cons, e, show decide (heads w = n) = true from b, Bool.true_and]
  rw [pool, grid _ _ _ p _ h]
  rfl

theorem finalSharp (ns : List Nat) : Sharp (savings ns) (hits (pool ns) allHome) := by
  induction ns with
  | nil => exact ⟨0,rfl⟩
  | cons n ns ih =>
    rw [finalStep]
    exact (exactCenter n).mul ih

end ReturnLaw
