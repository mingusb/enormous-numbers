import ClockValue

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

variable {I : Type 17} {s : I → Layout} {c : I → Context} {m n : Nat}

def Inputs (s : I → Layout) (c : I → Context) (m : Nat) : Prop :=
  ∀ j : Nat, Carries s (fun i => ((c i).drop j).headD .dead) m

theorem Inputs.tail (h : Inputs s c m) : Inputs s (fun i => (c i).tail) m := by
  intro j
  have e (i : I) : ((c i).tail.drop j).headD .dead =
      ((c i).drop (j+1)).headD .dead := by cases c i <;> simp
  simp only [e]
  exact h (j+1)

theorem Inputs.add0 (h : Inputs s c m) (A : Type) :
    Inputs (Clock.extend.{16,1,_} s (fun _ => A))
      (fun t => Cell.low t.2 :: c t.1) (m+1) := by
  intro j
  cases j with
  | zero =>
    exact carries0 ((here.{16,1,_} palette s (fun _ => A)).up (Nat.zero_le _))
  | succ j =>
    by_cases ex : Nonempty A
    · obtain ⟨a⟩ := ex
      have k := h j
      constructor
      · intro B f eq
        have u := k.low (f:=fun i => f ⟨i,a⟩) fun i => eq ⟨i,a⟩
        exact (Live.pull.{16,1,1,_} u (fun _ => A)).snap fun t =>
          small.inj ((eq ⟨t.1,a⟩).symm.trans (eq t))
      · intro B f eq
        have u := k.high (f:=fun i => f ⟨i,a⟩) fun i => eq ⟨i,a⟩
        exact (Live.pull.{16,10,1,_} u (fun _ => A)).snap fun t =>
          large.inj ((eq ⟨t.1,a⟩).symm.trans (eq t))
    · exact impossible fun ⟨i⟩ => ex ⟨i.2⟩

theorem Inputs.add9 (h : Inputs s c m) (A : Type 9) :
    Inputs (Clock.extend.{16,10,_} s (fun _ => A))
      (fun t => Cell.high t.2 :: c t.1) (m+1) := by
  intro j
  cases j with
  | zero =>
    exact carries9 ((here.{16,10,_} palette s (fun _ => A)).up (Nat.zero_le _))
  | succ j =>
    by_cases ex : Nonempty A
    · obtain ⟨a⟩ := ex
      have k := h j
      constructor
      · intro B f eq
        have u := k.low (f:=fun i => f ⟨i,a⟩) fun i => eq ⟨i,a⟩
        exact (Live.pull.{16,1,10,_} u (fun _ => A)).snap fun t =>
          small.inj ((eq ⟨t.1,a⟩).symm.trans (eq t))
      · intro B f eq
        have u := k.high (f:=fun i => f ⟨i,a⟩) fun i => eq ⟨i,a⟩
        exact (Live.pull.{16,10,10,_} u (fun _ => A)).snap fun t =>
          large.inj ((eq ⟨t.1,a⟩).symm.trans (eq t))
    · exact impossible fun ⟨i⟩ => ex ⟨i.2⟩

def Powered (w : Wire) (n : Nat) : Prop :=
  ∀ {I : Type 17} {s : I → Layout} {c : I → Context} {m : Nat},
    Inputs s c m → Carries s (fun i => w (c i)) (m+n)

theorem Powered.up {w} (pw : Powered w n) (h : n ≤ m) : Powered w m :=
  fun e => (pw e).up (Nat.add_le_add_left h _)

theorem poweredFetch : Powered (fun e => e.headD .dead) 0 := fun h => by
  simpa using h 0

theorem poweredShift {w} (pw : Powered w n) :
    Powered (fun e => w e.tail) n := fun h => pw h.tail

end
end ReturnLaw.Transfer
