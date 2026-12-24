import Traces
/- Scott Aaronson, "The Busy Beaver Frontier", sections 1 and 5.10.
States are represented by zero-based list positions. Table entry j represents
state j+1. The all-zero input is the empty list with implicit zeros on both sides.
A missing finite time makes no contribution to a maximum of positive times. -/
namespace BlogExample
open Dovetail Classical
noncomputable section
def longest : List Machine → Nat
  | [] => 0
  | m :: ms => max (delay ⟨m, []⟩) (longest ms)

def BB (n : Nat) := longest (tables n)

theorem longest_le (xs : List Machine) (t : Nat) :
    longest xs ≤ t ↔ ∀ m ∈ xs, delay ⟨m, []⟩ ≤ t := by
  induction xs with
  | nil => simp [longest]
  | cons m ms ih => simp [longest, Nat.max_le, ih]

theorem job_table (m : Machine) (n : Nat) :
    m ∈ tables n ↔ m.length = n ∧ Job.valid ⟨m, []⟩ := by
  rw [memTables]
  constructor
  · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩

/-- Characterize BB by its least upper bound on actual halting times. -/
theorem bb_spec (n t : Nat) :
    BB n ≤ t ↔ ∀ m : Machine, m.length = n → Job.valid ⟨m, []⟩ →
      Stops ⟨m, []⟩ → run ⟨m, []⟩ t = none := by
  rw [BB,longest_le]
  constructor
  · intro h m a b c
    exact still (delay_spec c).1 (h m ((job_table _ _).mpr ⟨a,b⟩))
  · intro h m e
    obtain ⟨a,b⟩ := (job_table _ _).mp e
    by_cases c : Stops ⟨m, []⟩
    · exact (delay_spec c).2 _ (h m a b c)
    · rw [delay,dite_eq_right c]; exact Nat.zero_le _

end
end BlogExample

namespace BoardTransfer.Frame
open Dovetail Classical
noncomputable section
abbrev Line := Nat → Bool
variable {M : Machine} {b i : Nat}
structure View where
  live : Bool
  state : Nat
  read : Bool
  left : Line
  right : Line

abbrev Trace := Nat → View

def bit (l : List Bool) (k : Nat) := l[k]?.getD false

theorem bit_zero (l : List Bool) : bit l 0 = l.headD false := by
  cases l <;> rfl

theorem bit_tail (l : List Bool) (k : Nat) : bit l.tail k = bit l (k+1) := by
  cases l <;> rfl

def view : Option Head → View
  | none => ⟨false,0,false,fun _ => false,fun _ => false⟩
  | some h => ⟨true,h.state,h.right.headD false,bit h.left,bit h.right.tail⟩

def history (m : Machine) : Trace := fun i => view (run ⟨m,[]⟩ i)

/-- Time t on the tape precedes step t+1. A final halt out of the designated
state counts as a beep. An inactive machine cannot subsequently beep. -/
def signal (T : Trace) (b t : Nat) := (T t).live = true ∧ (T t).state = b
def last (T : Trace) (b t : Nat) :=
  signal T b t ∧ ∀ u, signal T b u → u ≤ t

def exitTime (M : Machine) (b : Nat) :=
  if h : ∃ t, last (history M) b t then choose h + 1 else 0

theorem exit_spec : exitTime M b ≤ i ↔ ∀ t, last (history M) b t → t+1 ≤ i := by
  unfold exitTime
  split
  · rename_i h
    constructor
    · intro e t p
      exact Nat.le_trans (Nat.succ_le_succ ((choose_spec h).2 t p.1)) e
    · intro e
      exact e _ (choose_spec h)
  · rename_i h
    exact ⟨fun _ t p => False.elim (h ⟨t,p⟩),fun _ => Nat.zero_le _⟩

def competitors (n : Nat) := pairs (tables n) (List.range n)
def latestExit : List (Machine × Nat) → Nat
  | [] => 0
  | (M,b)::ms => max (exitTime M b) (latestExit ms)

def BBB (n : Nat) := latestExit (competitors n)

theorem exits (L : List (Machine × Nat)) :
    latestExit L ≤ i ↔ ∀ p ∈ L, exitTime p.1 p.2 ≤ i := by
  induction L with
  | nil => simp [latestExit]
  | cons p ps ih =>
    cases p
    simp [latestExit,Nat.max_le,ih]

/-- No fixed timeout. An infinite sequence of beeps has no last step and
makes no contribution. A finite nonempty sequence contributes its last step. -/
theorem bbb_spec (n i : Nat) :
    BBB n ≤ i ↔ ∀ M ∈ tables n, ∀ b < n, ∀ t, last (history M) b t → t+1 ≤ i := by
  rw [BBB,exits]
  constructor
  · intro h M ok b p
    apply exit_spec.mp
    apply h (M,b)
    exact List.mem_flatMap.mpr ⟨M,ok,List.mem_map.mpr ⟨b,List.mem_range.mpr p,rfl⟩⟩
  · rintro h ⟨M,b⟩ hp
    obtain ⟨N,q,v⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,ka,eq⟩ := List.mem_map.mp v
    cases eq
    exact exit_spec.mpr (h _ q _ (List.mem_range.mp ka))

end
end BoardTransfer.Frame

/- A new marked state exits one step after the simulated halt. -/
namespace BeaverOrder
open Dovetail BlogExample BoardTransfer.Frame
set_option maxHeartbeats 2000000
set_option autoImplicit false
def stopRow : Action × Action := (.halt,.halt)
def route (n : Nat) : Action → Action
  | .halt => .go false true n
  | a => a

def extend (m : Machine) (n k : Nat) : Machine :=
  m.map (fun x => (route n x.1, route n x.2)) ++ List.replicate (k+1) stopRow

theorem routed {a : Action} {n : Nat} (ha : a.legal n) (k : Nat) :
    (route n a).legal (n+(k+1)) := by
  cases a with
  | halt => exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
  | go w d t => exact Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)

theorem table {m : Machine} {n : Nat} (hm : m ∈ tables n) (k : Nat) :
    extend m n k ∈ tables (n+(k+1)) := by
  have ⟨len,valid⟩ := (job_table m n).mp hm
  have elen : (extend m n k).length = n+(k+1) := by simp [extend,len]
  apply (job_table _ _).mpr
  refine ⟨elen, ?_⟩
  intro r hr
  change r.1.legal (extend m n k).length ∧ r.2.legal (extend m n k).length
  rw [elen]
  rcases List.mem_append.mp hr with left|right
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp left
    have z : a.1.legal m.length ∧ a.2.legal m.length := valid a h
    rw [len] at z
    exact ⟨routed z.1 k, routed z.2 k⟩
  · rw [(List.mem_replicate.mp right).2]
    exact ⟨True.intro,True.intro⟩

theorem lookup {m : Machine} {n : Nat} (hm : m ∈ tables n) (k : Nat) (x : Head)
    (hx : x.state < n) :
    instruction (extend m n k) x = route n (instruction m x) ∧ (instruction m x).legal n := by
  have ⟨len,valid⟩ := (job_table _ _).mp hm
  have h : x.state < m.length := len.symm ▸ hx
  have leg : (m[x.state]).1.legal m.length ∧ (m[x.state]).2.legal m.length :=
    valid _ (List.getElem_mem h)
  rw [len] at leg
  unfold instruction extend
  rw [List.getElem?_append_left (by simpa only [List.length_map] using h),
    List.getElem?_map, List.getElem?_eq_getElem h]
  cases e : x.right.headD false <;> simp [leg.1,leg.2]

theorem sim {m : Machine} {n : Nat} (hm : m ∈ tables n) (hn : n > 0) (k t : Nat)
    (x : Head) (hr : run ⟨m,[]⟩ t = some x) :
    run ⟨extend m n k,[]⟩ t = some x ∧ x.state < n := by
  induction t generalizing x with
  | zero =>
    change some (Head.mk 0 [] []) = some x at hr
    cases hr
    exact ⟨rfl,hn⟩
  | succ t ih =>
    rw [run] at hr ⊢
    cases e : run ⟨m,[]⟩ t with
    | none => rw [e] at hr; cases hr
    | some y =>
      have ⟨shared,small⟩ := ih y e
      have ⟨l,ok⟩ := lookup hm k y small
      rw [e] at hr
      rw [shared]
      change step (extend m n k) (some y) = some x ∧ _
      change step m (some y) = some x at hr
      simp only [step] at hr ⊢
      rw [l]
      cases c : instruction m y with
      | halt => rw [c] at hr; cases hr
      | go w d u =>
        rw [c] at hr ok
        cases d <;> cases hr <;> exact ⟨rfl,ok⟩

theorem after {m : Machine} {n : Nat} (hm : m ∈ tables n) (hn : n > 0) (k t : Nat)
    (live : run ⟨m,[]⟩ t ≠ none) (done : run ⟨m,[]⟩ (t+1) = none) :
    last (BoardTransfer.Frame.history (extend m n k)) n (t+1) := by
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp live
  have ⟨same,small⟩ := sim hm hn k t x hx
  have ending : instruction m x = .halt := by
    rw [run,hx] at done
    change step m (some x) = none at done
    cases a : instruction m x with
    | halt => rfl
    | go w d u => cases d <;> simp [step,a] at done
  let y := Head.mk n (false :: x.left) x.right.tail
  have next : run ⟨extend m n k,[]⟩ (t+1) = some y := by
    rw [run,same]
    change step (extend m n k) (some x) = some y
    simp only [step]
    rw [(lookup hm k x small).1,ending]
    rfl
  have halt : run ⟨extend m n k,[]⟩ (t+1+1) = none := by
    rw [run,next]
    have len := ((job_table _ _).mp hm).1
    change step (extend m n k) (some y) = none
    have lastAct : instruction (extend m n k) y = .halt := by
      unfold instruction extend
      rw [List.getElem?_append_right (by simp [y,len])]
      simp [y,len,stopRow]
    simp [step,lastAct]
  constructor
  · unfold signal BoardTransfer.Frame.history
    rw [next]
    exact ⟨rfl,rfl⟩
  · intro u hu
    apply Nat.le_of_not_gt
    intro late
    have q := hu.1
    unfold BoardTransfer.Frame.history at q
    rw [still halt late] at q
    cases q

theorem comparison (n k : Nat) (pos : n > 0) : BBB (n+(k+1)) > BB n := by
  let b := BBB (n+(k+1))
  have lastBound := (bbb_spec (n+(k+1)) b).mp (Nat.le_refl _)
  have positive : b > 0 := by
    let m := List.replicate n stopRow
    have tm : m ∈ tables n := by
      apply (job_table _ _).mpr
      refine ⟨List.length_replicate, ?_⟩
      intro a ha
      rw [(List.mem_replicate.mp ha).2]
      exact ⟨True.intro,True.intro⟩
    have stop : run ⟨m,[]⟩ 1 = none := by simp [run,Dovetail.start,step,instruction,m,stopRow,pos]
    have z := lastBound _ (table tm k) n (by omega) 1 (after tm pos k 0 (by simp [run,Dovetail.start]) stop)
    omega
  apply Nat.lt_of_le_of_lt _ (show b-1 < b by omega)
  apply (bb_spec n (b-1)).mpr
  intro m len valid stops
  have tm := (job_table m n).mpr ⟨len,valid⟩
  have ⟨done,first⟩ := delay_spec stops
  apply still done
  cases e : delay ⟨m,[]⟩ with
  | zero => omega
  | succ t =>
    rw [e] at done
    have uns : run ⟨m,[]⟩ t ≠ none := fun bad => by have := first t bad; omega
    have z := lastBound _ (table tm k) n (by omega) _ (after tm pos k t uns done)
    omega

end BeaverOrder
