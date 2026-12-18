import Number106

/-! Small executable snapshots and proof-checked examples.

Only the bounded scheduler is evaluated. Computing the chosen stopping
round for an arbitrary protected width is a different question. -/
namespace Dovetail.Examples

def haltNow : Job := ⟨[(.halt,.halt)],[]⟩
def walkRight : Job := ⟨[(.go true true 0,.halt)],[]⟩
def twoSteps : Job := ⟨[(.go true false 1,.halt),(.halt,.halt)],[]⟩

theorem walks (t : Nat) :
    run walkRight t = some ⟨0,List.replicate t true,[]⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,List.replicate_succ]; rfl

theorem neverStops : ¬ Stops walkRight := by
  rintro ⟨t,h⟩
  rw [walks] at h
  cases h

theorem delayed : run twoSteps 1 ≠ none ∧ run twoSteps 2 = none := by
  exact ⟨(by intro h;cases h),rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem small :
    output 0 = 0 ∧ output 1 = 1 ∧ output 2 = 268435711 ∧
    admitted 2 = 28 ∧ size 2 = 29 ∧ admitted 3 = 6643 ∧ size 3 = 6672 ∧
    locate haltNow = 3 ∧ locate walkRight = 23 ∧ locate twoSteps = 5185 ∧
    decode (output 2) haltNow = some 1 ∧ decode (output 2) walkRight = none := by
  decide +kernel

/-- Every one-state machine on a blank tape that moves on its first
step keeps moving in the same direction, seeing zero forever. -/
def sweep (b r : Bool) (a : Action) : Job := ⟨[(.go b r 0,a)],[]⟩

theorem sweepRuns (b r a t) : run (sweep b r a) t ≠ none := by
  have invariant (n) : ∃ l u : List Bool,
      run (sweep b r a) n = some ⟨0,(if r then l else []),(if r then [] else u)⟩ ∧
      u.headD false = false := by
    induction n with
    | zero => exact ⟨[],[],by cases r <;> exact ⟨rfl,rfl⟩⟩
    | succ i ih =>
      obtain ⟨l,u,e,c⟩ := ih
      rw [run,e]
      cases r with
      | true => exact ⟨b::l,[],rfl,rfl⟩
      | false =>
        refine ⟨[],false::b::u.tail,?_,rfl⟩
        simp only [step,instruction,sweep,List.getElem?_cons_zero,Bool.false_eq_true,
          ite_false,c,List.tail_nil,List.headD_nil]
  obtain ⟨_,_,e,_⟩ := invariant t
  rw [e]
  exact nofun

def simple : Job → Bool
  | ⟨[(.go _ _ 0,_)],[]⟩ => true
  | p => (run p 1).isNone

theorem firstOnly {p : Job} (v : simple p = true) (s : Stops p) : run p 1 = none := by
  unfold simple at v
  split at v
  next b r a =>
    obtain ⟨t,e⟩ := s
    exact False.elim (sweepRuns b r a t e)
  exact Option.isNone_iff_eq_none.mp v

theorem firstDelay {p : Job} (v : simple p = true) : delay p ≤ 1 := by
  unfold delay
  split
  next s =>
    have h := firstOnly v s
    have e (k : Nat) : run p (k+1) = none := by
      induction k with
      | zero => exact h
      | succ k ih => rw [run,ih];rfl
    suffices u : ∀ k : Nat, rewind p k ≤ 1 from u _
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      cases k with
      | zero => exact Nat.le_refl _
      | succ k => rw [rewind,e];exact ih
  exact Nat.zero_le _

theorem onlySmall (l : List Job)
    (v : l.all (fun p => simple p && decide (p.cost ≤ 1)) = true) : latest l ≤ 2 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
    rw [latest,Nat.max_le]
    exact ⟨Nat.add_le_add v.1.2 (firstDelay v.1.1),ih v.2⟩

set_option maxRecDepth 4096 in
theorem secondRound : finish 2 = 2 := by
  exact Nat.max_eq_left (onlySmall _ (by decide +kernel))

theorem exampleValue : record 2 = 268435711 := by
  rw [record,secondRound]
  exact small.2.2.1

/-- Compare every address and decoded observation in the first three
positive rounds with direct simulation. -/
def crossCheck (r : Nat) : Bool :=
  let z := output r
  (roster r).zipIdx.all fun (p,i) =>
    locate p == i && decode z p == (List.range (r-p.cost+1)).find? fun t =>
      (run p t).isNone

#guard [1,2,3].all crossCheck
#guard [1,2,3].map (fun r => ((flags r).filter id).length) == [1,8,751]
#guard decode (output 3) twoSteps == none
#eval [1,2,3].map fun r => (r,admitted r,size r,((flags r).filter id).length)
#eval [haltNow,walkRight].map fun p => (locate p, decode (output 2) p)

end Dovetail.Examples
#print axioms Dovetail.Examples.small
#print axioms Dovetail.Examples.neverStops
#print axioms Dovetail.Examples.delayed
#print axioms Dovetail.Examples.exampleValue
