import ColorParity

namespace TreeColors
noncomputable section
namespace Threshold
open Machine Expr Query Scan

def parityProc := test y zero (test (dec y) (inc zero) (call zero (dec (dec y)) zero))
def proc := test x parityProc routine
def start := inc (inc (mul (inc (inc zero)) (call x zero x)))
def transition :=
  test z (test y start (inc start))
    (test y x (test (call zero x zero) (inc x) (dec x)))
def device (p e : Expr) : Box := ⟨p,e,proc,transition⟩

theorem fits : cost proc + cost transition ≤ 256 := by decide +kernel

theorem rankRun (k b a : Nat) (h : 4 ≤ a) : Eval proc proc a (k+1) b (arrows a k b) := by
  induction k generalizing b with
  | zero =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    exact .no .vx (.no .vy (.yes (.down .vy) (.product .vx .vz)))
  | succ k ih =>
    induction b with
    | zero =>
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      exact .no .vx (.no .vy (.no (.down .vy) (.yes .vz (.up .lit))))
    | succ b hb =>
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      exact .no .vx (.no .vy (.no (.down .vy) (.no .vz
        (.run .vx (.down .vy) (.run .vx .vy (.down .vz) hb) (ih _)))))

theorem unitRun {a} (l : 4 ≤ a) (b c : Nat) :
    Eval proc (call x (dec x) x) a b c (PlotScale.unit a) := by
  apply Eval.run .vx (.down .vx) .vx
  rw [show a-1 = a-2+1 by omega]
  exact rankRun _ _ _ l

theorem outer {a} (h : 4 ≤ a) (k : Nat) :
    Eval proc proc a 0 k (repeatOp PlotScale.unit k a) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    exact .no .vx (.yes .vy (.yes .vz .vx))
  | succ k ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [Vectors.turn]
    have t := PlotScale.rise h
    exact .no .vx (.yes .vy (.no .vz
      (.run (unitRun h ..) .lit (.down .vz) (ih (by omega)))))

def state (k : Nat) (b : Bool) := 2*k + b.toNat

theorem oddRun (k) (b : Bool) : Eval proc proc 0 (state k b) 0 b.toNat := by
  induction k with
  | zero =>
    cases b with
    | false => exact .yes .vx (.yes .vy .lit)
    | true => exact .yes .vx (.no .vy (.yes (.down .vy) (.up .lit)))
  | succ k ih =>
    rw [show state (k+1) b = state k b + 2 by unfold state; omega]
    exact .yes .vx (.no .vy (.no (.down .vy)
      (.run .lit (.down (.down .vy)) .lit ih)))

theorem next (k i) (b u : Bool) :
    Eval proc transition (state k b) u.toNat (i+1) (state k (b ^^ u)) := by
  cases u with
  | false =>
    rw [Bool.xor_false]
    exact .no .vz (.yes .vy .vx)
  | true =>
    cases b with
    | false =>
      exact .no .vz (.no .vy (.yes (.run .lit .vx .lit (oddRun k false)) (.up .vx)))
    | true =>
      exact .no .vz (.no .vy (.no (.run .lit .vx .lit (oddRun k true)) (.down .vx)))

theorem firstRead {s} (h : 4 ≤ s) (u : Bool) :
    Eval proc transition s u.toNat 0 (state (repeatOp PlotScale.unit s s) u + 2) := by
  have p : Eval proc start s u.toNat 0 (2*repeatOp PlotScale.unit s s + 2) :=
    .up (.up (.product (.up (.up .lit)) (.run .vx .lit .vx (outer h s))))
  cases u with
  | false => exact .yes .vz (.yes .vy p)
  | true => exact .yes .vz (.no .vy (.up p))

theorem countdown (p e) (x : Tape) (i k) (b : Bool) :
    Walk (device p e) x (i+1) (state k b) (parity x (i+1) b (k+1)) := by
  have q (k i b) : Scan.read (device p e) x (i+1) (state k b) (state k (b ^^ x (i+1))) :=
    next k i b _
  induction k generalizing i b with
  | zero =>
    rw [parity,parity]
    have t := q 0 i b
    cases u : b ^^ x (i+1) with
    | false => rw [u] at t;exact .off t
    | true => rw [u] at t;exact .on t
  | succ k ih =>
    rw [parity]
    have t := q (k+1) i b
    rw [show state (k+1) (b ^^ x (i+1)) = state k (b ^^ x (i+1)) + 2 by unfold state;omega] at t
    exact .move t (ih _ _)

theorem reads {n p e s} (h : 4 ≤ s) (r : Eval p e n 0 0 s) :
    Computes n (device p e) (fun x => parity x 0 false (repeatOp PlotScale.unit s s + 2)) := by
  refine ⟨s,r,?_⟩
  intro x
  have z : Scan.read (device p e) x 0 s (state (repeatOp PlotScale.unit s s) (x 0) + 2) :=
    firstRead h (x 0)
  dsimp only
  rw [parity,Bool.false_xor]
  exact .move z (countdown ..)

theorem depth {n} (h : 256 ≤ n) :
    repeatOp PlotScale.unit (Machine.best n) (Machine.best n) + 2 ≤ run n := by
  have a : 2 ≤ n := by omega
  obtain ⟨p,e,b,w⟩ := (bestSpec a).1
  have high : n < Machine.best n :=
    exceed (p:=.zero) (e:=.x) (show 1 + 1 < n by omega) .vx
  have u := reads (by omega : 4 ≤ Machine.best n) w
  exact (exactRun a).2 _ ⟨device p e,⟨b,Nat.le_trans fits h⟩,_,u,
    exactParity ..,fun d => necessary _ _ d _⟩

theorem lower {n} (h : 256 ≤ n) : repeatOp PlotScale.unit (Machine.best n) n < run n := by
  have high : n < Machine.best n :=
    exceed (p:=.zero) (e:=.x) (show 1 + 1 < n by omega) .vx
  have t := PlotScale.iterMono (by omega : 4 ≤ n) (Nat.le_of_lt high) (Machine.best n)
  have v := depth h
  omega

end Threshold

theorem thirtyFifthLarge : 256 ≤ thirtyFifthEntry :=
  Nat.le_trans thirtyFourthLarge (Nat.le_of_lt thirtyFifthWins)

namespace PlotScale
theorem thirtySixthJump : repeatOp unit (Machine.best thirtyFifthEntry) thirtyFifthEntry < thirtySixthEntry :=
  Threshold.lower thirtyFifthLarge
end PlotScale

theorem thirtySixthWins : thirtyFifthEntry < thirtySixthEntry := by
  have a := thirtyFifthLarge
  have b := Machine.lower (Nat.le_trans (by decide : 64 ≤ 256) a)
  have u : 4 ≤ thirtyFifthEntry := Nat.le_trans (by decide) a
  have g : 4 ≤ Machine.best thirtyFifthEntry := Nat.le_trans (PlotScale.iterBound u _) (Nat.le_of_lt b)
  exact Nat.lt_trans (PlotScale.steps u (by omega : 0 < Machine.best thirtyFifthEntry))
    PlotScale.thirtySixthJump

end
end TreeColors
