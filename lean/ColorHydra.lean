import ColorStream

/-! A hydra battle indexed by well-founded trees with countable fans.
The clock controls both the number of copies and the branch of a fan.
The score takes a maximum over every attack order. -/
namespace TreeColors
noncomputable section
namespace Hydra

inductive Head where
  | tip
  | grow (h : Head)
  | fan (f : Nat → Head)

open Head

def spawn (t : Nat) : Head → List Head
  | tip => []
  | grow h => List.replicate (t+1) h
  | fan f => [f t]

inductive Move (t : Nat) : List Head → List Head → Prop
  | cut {h s} : Move t (h::s) (spawn t h ++ s)
  | pass {h s u} : Move t s u → Move t (h::s) (h::u)

inductive Battle : List Head → Nat → Nat → Prop
  | done {t} : Battle [] t t
  | step {s u t m} : Move t s u → Battle u (t+1) m → Battle s t m

/-- The operation on the left determines the shape of the fan and
the operation on the right gives the initial head in every branch. -/
def lift : Head → Head → Head
  | tip => grow
  | grow h => fun a => fan (fun t => repeatOp (lift h) (t+1) a)
  | fan f => fun a => fan (fun t => lift (f t) a)

def crown (k : Nat) := repeatOp (fun h => lift h tip) k tip
def summit := fan crown

def run (n : Nat) :=
  peak (fun m => Battle (List.replicate n summit) n m) - n

end Hydra

def tenthEntry := Hydra.run ninthEntry

namespace Hydra
open Head

/-- Forget the clock and permit arbitrary choices of time. -/
def Next (u s : List Head) := ∃ t, Move t s u

theorem split {t u} (a b : List Head) (r : Move t (a ++ b) u) :
    (∃ a', Move t a a' ∧ u = a' ++ b) ∨ (∃ b', Move t b b' ∧ u = a ++ b') := by
  induction a generalizing u with
  | nil => exact .inr ⟨_,r,rfl⟩
  | cons h s ih =>
    rw [List.cons_append] at r
    cases r with
    | cut =>
      exact .inl ⟨_,.cut,(List.append_assoc ..).symm⟩
    | pass p =>
      rcases ih p with ⟨w,q,rfl⟩ | ⟨w,q,rfl⟩
      · exact .inl ⟨_,.pass q,rfl⟩
      exact .inr ⟨_,q,rfl⟩

theorem emptyAcc : Acc Next [] := by
  constructor
  rintro _ ⟨_,r⟩
  cases r

theorem joined {a b : List Head} (p : Acc Next a) (q : Acc Next b) : Acc Next (a ++ b) := by
  induction p generalizing b with
  | intro a _ left =>
    induction q with
    | intro b sub right =>
      constructor
      rintro u ⟨t,r⟩
      rcases split a b r with ⟨w,e,rfl⟩ | ⟨w,e,rfl⟩
      · exact left w ⟨t,e⟩ (.intro b sub)
      exact right w ⟨t,e⟩

theorem copies {h : Head} (a : Acc Next [h]) (k : Nat) :
    Acc Next (List.replicate k h) := by
  induction k with
  | zero => exact emptyAcc
  | succ k ih => rw [List.replicate_succ]; exact joined a ih

theorem oneHead (h : Head) : Acc Next [h] := by
  induction h with
  | tip =>
    constructor
    rintro _ ⟨t,r⟩
    cases r with
    | cut => exact emptyAcc
    | pass p => cases p
  | grow h ih =>
    constructor
    rintro _ ⟨t,r⟩
    cases r with
    | cut => rw [List.append_nil]; exact copies ih (t+1)
    | pass p => cases p
  | fan f ih =>
    constructor
    rintro _ ⟨t,r⟩
    cases r with
    | cut => exact ih t
    | pass p => cases p

theorem termination : WellFounded Next := by
  constructor
  intro s
  induction s with
  | nil => exact emptyAcc
  | cons h _ ih => exact joined (oneHead h) ih

def choices (t : Nat) : List Head → List (List Head)
  | [] => []
  | h::s => (spawn t h ++ s) :: (choices t s).map (List.cons h)

theorem choicesExact (t : Nat) (s u : List Head) :
    u ∈ choices t s ↔ Move t s u := by
  induction s generalizing u with
  | nil => exact ⟨fun r => (by cases r),fun r => (by cases r)⟩
  | cons h s ih =>
    rw [choices,List.mem_cons,List.mem_map]
    constructor
    · rintro (rfl|⟨v,p,rfl⟩)
      · exact .cut
      exact .pass ((ih v).mp p)
    intro p
    cases p with
    | cut => exact .inl rfl
    | pass q => exact .inr ⟨_,(ih _).mpr q,rfl⟩

/-- Turn a list of local bounds into one uniform numerical bound. -/
theorem common {A : Type} (l : List A) (P : A → Nat → Prop)
    (h : ∀ a ∈ l, ∃ b, ∀ i, P a i → i ≤ b) :
    ∃ b, ∀ a ∈ l, ∀ i, P a i → i ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨b,u⟩ := h a List.mem_cons_self
    obtain ⟨c,v⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨b+c,?_⟩
    intro x m i p
    rcases List.mem_cons.mp m with e|e
    · subst x
      exact Nat.le_trans (u i p) (Nat.le_add_right ..)
    exact Nat.le_trans (v x e i p) (Nat.le_add_left ..)

theorem exactStop (s : List Head) (t : Nat) : Peak (Battle s t) (peak (Battle s t)) := by
  induction s using termination.induction generalizing t with
  | h s ih =>
    cases s with
    | nil =>
      exact hasPeak (b:=t) (fun _ p => by cases p with
        | done => exact Nat.le_refl _
        | step r _ => cases r) ⟨_,.done⟩
    | cons a s =>
      have localBound (u) (m : u ∈ choices t (a::s)) :
          ∃ b, ∀ i, Battle u (t+1) i → i ≤ b :=
        ⟨_,(ih u ⟨t,(choicesExact _ _ _).mp m⟩ (t+1)).2⟩
      obtain ⟨b,v⟩ := common (choices t (a::s)) (fun u => Battle u (t+1)) localBound
      apply hasPeak (b:=b)
      · intro i p
        cases p with
        | step r q => exact v _ ((choicesExact _ _ _).mpr r) i q
      exact ⟨_,.step .cut (ih _ ⟨t,.cut⟩ (t+1)).1⟩

/-- Finish every offspring of the leftmost head before attacking the
remaining heads. -/
def clock : Head → Rate
  | tip => fun t => t+1
  | grow h => fun t => repeatOp (clock h) (t+1) (t+1)
  | fan f => fun t => clock (f t) (t+1)

theorem laterTime (h : Head) (t : Nat) : t < clock h t := by
  induction h generalizing t with
  | tip => exact Nat.lt_succ_self _
  | grow h ih =>
    exact Nat.le_trans (Nat.le_add_right (t+1) (t+1))
      (Vectors.iterGE ih (t+1) (t+1))
  | fan f ih => exact Nat.lt_trans (Nat.lt_succ_self _) (ih _ _)

theorem appendMove {s u t} (p : Move t s u) (v : List Head) :
    Move t (s ++ v) (u ++ v) := by
  induction p with
  | cut => rw [List.append_assoc]; exact .cut
  | pass _ ih => exact .pass ih

theorem appendBattle {s u t m n} (p : Battle s t m) (q : Battle u m n) :
    Battle (s ++ u) t n := by
  induction p with
  | done => exact q
  | step r _ ih => exact .step (appendMove r _) (ih q)

theorem repeatBattle {h : Head} (p : ∀ t, Battle [h] t (clock h t)) (k t : Nat) :
    Battle (List.replicate k h) t (repeatOp (clock h) k t) := by
  induction k generalizing t with
  | zero => exact .done
  | succ k ih =>
    rw [List.replicate_succ,Vectors.turn]
    exact appendBattle (p t) (ih _)

theorem strategy (h : Head) (t : Nat) : Battle [h] t (clock h t) := by
  induction h generalizing t with
  | tip => exact .step .cut .done
  | grow h ih =>
    apply Battle.step Move.cut
    rw [List.append_nil]
    exact repeatBattle ih (t+1) (t+1)
  | fan f ih => exact .step .cut (ih t (t+1))

theorem lower (n : Nat) : repeatOp (clock summit) n n - n ≤ run n :=
  Nat.sub_le_sub_right ((exactStop (List.replicate n summit) n).2 _
    (repeatBattle (strategy summit) n n)) n

end Hydra

end
end TreeColors
