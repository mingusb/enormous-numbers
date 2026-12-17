import ColorHilbert

/-! Public-coin one-way communication. Alice has the data, Bob has
a mask, and both know the controller. Every input pair is tested. -/
namespace TreeColors
open Classical
noncomputable section
namespace Wire
open Query Suite Lot

def masked (x y : Tape) : Tape := fun i => x i && y i

abbrev Writer := Nat → Tape → Nat
abbrev Reader := Nat → Nat → Tape → Bool

def Correct (f : Tape → Bool) (K : Nat) (E : Writer) (D : Reader) :=
  ∀ x y, 7*K ≤ 8*tally (List.range K) (fun s => D s (E s x) y = f (masked x y))

def Works (f : Tape → Bool) (b : Nat) :=
  ∃ K, 0 < K ∧ ∃ E D, (∀ s x, E s x < 2^b) ∧ Correct f K E D

def Enough (n b : Nat) := ∀ f, Allowed n f → Works f b
def bits (n : Nat) := minimum (Enough n)

end Wire

def twentyFirstEntry := Wire.bits twentiethEntry

namespace Wire
open Query Suite Lot

theorem sendAll (n) : Enough n (horizon n) := by
  intro f h
  let k := horizon n
  let L := inputs k
  let t := fun x => choose (sampleOf k x)
  have m (x) : L.idxOf (t x) < L.length :=
    List.idxOf_lt_length_iff.mpr (choose_spec (sampleOf k x)).1
  let E : Writer := fun _ x => L.idxOf (t x)
  let D : Reader := fun _ i y => f (masked (L.getD i Blank) y)
  refine ⟨1,Nat.zero_lt_one,E,D,fun _ x =>
    Nat.lt_of_lt_of_eq (m x) (Suite.length _),?_⟩
  intro x y
  have a (s) : D s (E s x) y = f (masked x y) := by
    unfold D E
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (m x),List.getElem_idxOf (m x)]
    apply universal n _ h
    intro i p
    unfold masked
    rw [(choose_spec (sampleOf k x)).2 i p]
    rfl
  have e : (fun s => D s (E s x) y = f (masked x y)) = (fun _ => True) :=
    funext (fun s => propext (iff_true_intro (a s)))
  rw [e,total,List.length_range]
  decide

theorem best (n) : Enough n (bits n) ∧ ∀ b, Enough n b → bits n ≤ b :=
  minimumSpec (P:=Enough n) ⟨_,sendAll n⟩

variable {A B : Type}

theorem const (l : List A) (k : Nat) : sum l (fun _ => k) = l.length*k := by
  induction l with
  | nil => change 0 = 0*k; rw [Nat.zero_mul]
  | cons x l ih => rw [sumStep,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem swap (l : List A) (s : List B) (f : A → B → Nat) :
    sum l (fun x => sum s (f x)) = sum s (fun y => sum l (fun x => f x y)) := by
  induction l with
  | nil => change 0 = sum s (fun _ => 0); rw [const,Nat.mul_zero]
  | cons x l ih => simp only [sumStep,sumAdd,ih]

theorem join (l r : List A) (f : A → Nat) :
    sum (l++r) f = sum l f + sum r f := by simp [sum]

theorem applied (l : List A) (f : B → Nat) (v : A → B) :
    sum (l.map v) f = sum l (fun x => f (v x)) := by simp [sum,Function.comp_def]

theorem term {x : A} {l : List A} (e : x ∈ l) (f : A → Nat) : f x ≤ sum l f := by
  induction l with
  | nil => cases e
  | cons y l ih =>
    rw [sumStep]
    rcases List.mem_cons.mp e with rfl|w
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih w) (Nat.le_add_left ..)

def hit (x y : Bool) := if x = y then 1 else 0
def tail (x : Tape) : Tape := fun i => x (i+1)
def matchesAt : Nat → Tape → Tape → Nat
  | 0,_,_ => 0
  | m+1,x,y => matchesAt m (tail x) (tail y) + hit (x 0) (y 0)

theorem allVotes (y : Tape) (m : Nat) :
    sum (inputs m) (fun x => 2^matchesAt m x y) = 3^m := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    have split (v : Bool) :
        sum (inputs m) (fun x => 2^matchesAt (m+1) (front v x) y) =
        3^m * 2^hit v (y 0) := by
      simp only [matchesAt,Nat.pow_add]
      exact (sumMul (fun x => 2^matchesAt m x (tail y)) (inputs m) (2^hit v (y 0))).trans
        (congrArg (fun n => n * 2^hit v (y 0)) (ih (tail y)))
    rw [inputs,join,applied,applied,split,split,← Nat.mul_add,Nat.pow_succ]
    cases y 0 <;> rfl

theorem expected (s : List Nat) (m : Nat) (x : Tape) (f : Nat → Tape)
    (h : ∀ i, i < m → 7*s.length ≤ 8*tally s (fun u => f u i = x i)) :
    7*s.length*m ≤ 8*sum s (fun u => matchesAt m x (f u)) := by
  induction m generalizing x f with
  | zero => rw [Nat.mul_zero]; exact Nat.zero_le _
  | succ m ih =>
    have t := ih (tail x) (fun i => tail (f i)) (fun j l => h _ (Nat.succ_lt_succ l))
    have a := h 0 (Nat.succ_pos _)
    have eq : tally s (fun u => f u 0 = x 0) = sum s (fun u => hit (x 0) (f u 0)) := by
      unfold tally
      apply congrArg (sum s)
      funext u
      simp [hit,eq_comm]
    rw [eq] at a
    simp only [matchesAt,sumAdd,Nat.mul_succ,Nat.mul_add]
    exact Nat.add_le_add t a

theorem tangent (x b : Nat) : (x+1)*2^b ≤ 2^x + b*2^b := by
  by_cases h : x < b
  · exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_left ..)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have a := Nat.mul_le_mul_right (2^b) (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
  rw [Nat.pow_add,Nat.add_assoc,Nat.add_mul,Nat.mul_comm (2^b)]
  omega

theorem convex (s : List A) (f : A → Nat) {b} (h : s.length*b ≤ sum s f) :
    s.length*2^b ≤ sum s (fun x => 2^f x) := by
  have a := sumMono (fun x => tangent (f x) b) s
  rw [sumMul,sumAdd,sumAdd,const s 1,const] at a
  rw [Nat.mul_one,Nat.add_mul,← Nat.mul_assoc s.length] at a
  have r := Nat.mul_le_mul_right (2^b) h
  omega

end Wire

end
end TreeColors
