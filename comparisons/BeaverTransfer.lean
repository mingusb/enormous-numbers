import Transcript
import Aaronson107

/-!
Ordinary Busy Beaver uses the maximum blank-tape halting time.
Beeping Busy Beaver uses the maximum last exit from a designated
state. The latter time can exist even when the machine never halts.
Conventions follow Aaronson, The Busy Beaver Frontier, sections 1
and 5.10. The first step is numbered 1.
-/
namespace BoardTransfer.Frame
open Dovetail TreeColors BlogExample Classical
noncomputable section

variable {C : Frame} {T U : Trace} {m n i j a b t u : Nat} {M N : Machine}

theorem halted : run ⟨M,[]⟩ t = none ↔ (history M t).live = false := by
  unfold history
  cases run ⟨M,[]⟩ t <;> simp [view]

theorem bb_bound (cap : BB n ≤ j) (depth : 22 ≤ C.d) (size : C.Num m n)
    (time : C.Num i j) : BB m ≤ i := by
  rw [bb_spec] at cap ⊢
  intro M len legal stopped
  obtain ⟨D,N,s,e,ok,x⟩ := carry ((job_table M m).mpr ⟨len,legal⟩) size depth
  have z : Stops ⟨N,[]⟩ := by
    obtain ⟨t,p⟩ := stopped
    obtain ⟨E,u,r,k,h⟩ := D.chooseL (by omega) t
    exact ⟨u,halted.mpr (((x.up r).live.same (by omega) h).symm.trans (halted.mp p))⟩
  obtain ⟨a,b⟩ := (job_table N n).mp ok
  exact halted.mpr ((x.live.same (by omega) (s.num time)).trans (halted.mp (cap N a b z)))

/-- A graph is characterized by which integers are upper bounds. -/
theorem fromBounds {r : Nat} {f : Nat → Nat}
    (h : ∀ ⦃C : Frame⦄, ∀ ⦃m n i j⦄, f n ≤ j → r ≤ C.d → C.Num m n → C.Num i j → f m ≤ i) :
    Stable (r+5) f := by
  have one {D : Frame} {m n i j} (d : r+5 ≤ D.d) (p : D.Num m n)
      (q : D.Num i j) (w : f m = i) : f n = j := by
    refine Nat.le_antisymm (h (Nat.le_of_eq w) (show r ≤ D.flip.d from
      (show r ≤ D.d from by omega)) p.rev q.rev) ?_
    obtain ⟨E,x,s,e,a⟩ := D.chooseR (by omega) (f n)
    have l := h (Nat.le_refl _) (by omega : r ≤ E.d) (s.num p) a
    rw [w] at l
    exact Nat.le_of_not_gt (fun y => (Nat.not_lt_of_le l) ((a.lt (s.num q)).mpr y))
  exact fun C d _ _ _ _ p q => ⟨one d p q,one (D:=C.flip) d p.rev q.rev⟩

theorem bb_stable : Stable 27 BB := fromBounds (r:=22) (f:=BB) (fun _ _ _ _ _ => bb_bound)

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


theorem Traces.signal (x : C.Traces T U) (d : 4 ≤ C.d)
    (state : C.Num a b) (time : C.Num t u) :
    Frame.signal T a t ↔ Frame.signal U b u :=
  and_congr (congrArg (· = true) (x.live.same d time) |> Iff.of_eq)
    (x.state C.refl d time state)

theorem Traces.last (x : C.Traces T U) (d : 5 ≤ C.d)
    (state : C.Num a b) (time : C.Num t u) (h : Frame.last T a t) :
    Frame.last U b u := by
  refine ⟨(x.signal (by omega) state time).mp h.1,?_⟩
  intro v w
  obtain ⟨D,i,s,e,l⟩ := C.chooseR d v
  have c := ((x.up s).signal (by omega) (s.num state) l).mpr w
  exact Nat.le_of_not_gt (mt ((s.num time).lt l).mpr (Nat.not_lt_of_le (h.2 i c)))

theorem bbb_bound (cap : BBB n ≤ j) (depth : 22 ≤ C.d) (size : C.Num m n)
    (time : C.Num i j) : BBB m ≤ i := by
  rw [bbb_spec] at cap ⊢
  intro M ok a small t final
  obtain ⟨D,N,s,e,v,x⟩ := carry ok size depth
  obtain ⟨E,b,p,o,w⟩ := D.chooseL (by omega) a
  obtain ⟨F,u,q,z,y⟩ := E.chooseL (by omega) t
  have fin := (x.up (p.thenSub q)).last (by omega) (q.num w) y final
  have k : b < n := (w.lt (p.num (s.num size))).mp small
  have g : u < j := cap N v b k u fin
  exact (y.lt (q.num (p.num (s.num time)))).mpr g

theorem bbb_stable : Stable 27 BBB :=
  fromBounds (r:=22) (f:=BBB) (fun _ _ _ _ _ => bbb_bound)

theorem Stable.score {r f} (l : Stable r f) (k n : Nat) (e : n+r+2 ≤ k) :
    2^(f n) ≤ mask k := by
  apply bitBound
  intro j p col
  obtain ⟨C,d,x⟩ := start col
  obtain ⟨D,s,y,h⟩ := C.fixed n (by omega)
  have eq : f n = j := (l (by omega) h (s.num x)).mpr rfl
  exact Nat.ne_of_lt p eq.symm

theorem Stable.beaten {r f} (l : Stable r f) (n : Nat) (e : n+r+2 ≤ 2^512) :
    f n < entry :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (l.score _ n e)

attribute [local irreducible] entry BBB BB repeatOp
set_option exponentiation.threshold 512 in
theorem beeping1000 : BBB 1000 < entry :=
  bbb_stable.beaten 1000 (by decide +kernel)

def nestedBB (n : Nat) := repeatOp BB (BB n) n

theorem nested (n : Nat) (e : n+51+2 ≤ 2^512) : nestedBB n < entry :=
  Stable.beaten (r:=51) (f:=fun x => repeatOp BB (BB x) x) (bb_stable.repeat bb_stable) n e

set_option exponentiation.threshold 512 in
theorem ordinary100 : nestedBB 100 < entry :=
  nested 100 (by decide +kernel)

#print axioms bb_stable
#print axioms bbb_spec
#print axioms bbb_stable
#print axioms beeping1000
#print axioms ordinary100

end
end BoardTransfer.Frame
