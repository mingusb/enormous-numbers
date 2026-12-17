import ColorBid

namespace TreeColors
noncomputable section
namespace Bid
open Machine Expr Scan

def lowBit := test z zero (test (dec z) (inc zero) (call zero zero (dec (dec z))))
def minus := test (dec y) zero (test z (dec y) (call zero (dec y) (dec z)))
def proc := test x (test y lowBit minus) routine
def checkBid := call zero (inc (call x zero x)) y
def referee := test x (inc zero)
  (test (call zero zero x)
    (test z (test checkBid zero (inc zero)) (mul (inc (inc zero)) z))
    (dec x))

def contest (p e : Expr) : Box := ⟨p,e,proc,referee⟩
def board := Eval proc referee
def due (m : Nat) := repeatOp PlotScale.unit (2*m) (2*m)

theorem cheap : cost proc + cost referee ≤ 256 := by decide +kernel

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


theorem parity (k) (t : Bool) : Eval proc proc 0 0 (2*k+t.toNat) t.toNat := by
  induction k with
  | zero =>
    cases t with
    | false => exact .yes .vx (.yes .vy (.yes .vz .lit))
    | true => exact .yes .vx (.yes .vy (.no .vz (.yes (.down .vz) (.up .lit))))
  | succ k ih =>
    rw [show 2*(k+1)+t.toNat = 2*k+t.toNat+2 by omega]
    exact .yes .vx (.yes .vy (.no .vz (.no (.down .vz)
      (.run .lit .lit (.down (.down .vz)) ih))))

theorem sub (i j) : Eval proc proc 0 (i+1) j (i-j) := by
  induction i generalizing j with
  | zero => rw [Nat.zero_sub];exact .yes .vx (.no .vy (.yes (.down .vy) .lit))
  | succ i ih =>
    cases j with
    | zero => exact .yes .vx (.no .vy (.no (.down .vy) (.yes .vz (.down .vy))))
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact .yes .vx (.no .vy (.no (.down .vy) (.no .vz
        (.run .lit (.down .vy) (.down .vz) (ih j)))))

theorem quoteBid {m} (h : 2 ≤ m) (a b) : Eval proc checkBid (2*m) a b (due m-a) :=
  .run .lit (.up (.run .vx .lit .vx (outer (by omega) _))) .vy (sub _ _)

theorem check {m} (h : 2 ≤ m) (a) :
    board (2*m) a 0 (if due m ≤ a then 0 else 1) := by
  have p := quoteBid h a 0
  have v : Eval proc x (2*m) a 0 (2*m-1+1) := by rw [Nat.sub_add_cancel (by omega)];exact .vx
  have t : Eval proc (call zero zero x) (2*m) a 0 0 := .run .lit .lit .vx (parity m false)
  split
  · rw [Nat.sub_eq_zero_of_le (by assumption)] at p
    exact .no v (.yes t (.yes .vz (.yes p .lit)))
  rw [show due m-a = due m-a-1+1 by omega] at p
  exact .no v (.yes t (.yes .vz (.no p (.up .lit))))

theorem delay {m} (h : 2 ≤ m) (a j) : board (2*m) a (j+1) (2*(j+1)) := by
  have v : Eval proc x (2*m) a (j+1) (2*m-1+1) := by rw [Nat.sub_add_cancel (by omega)];exact .vx
  have t : Eval proc (call zero zero x) (2*m) a (j+1) 0 := .run .lit .lit .vx (parity m false)
  exact .no v (.yes t (.no .vz (.product (.up (.up .lit)) .vz)))

theorem tick (j a b) : board (2*j+1) a b (2*j) :=
  .no .vx (.no (.run .lit .lit .vx (parity j true)) (.down .vx))

theorem stuck (a b) : board 0 a b 1 := .yes .vx (.up .lit)

theorem trap {s} (h : Win board s) : s ≠ 0 := by
  induction h with
  | @move s a _ _ ih =>
    intro r
    subst s
    exact ih 0 0 (stuck a 0) rfl

theorem escape (j) : Win board (2*j+1) := by
  induction j with
  | zero =>
    refine .move 0 (fun b => ⟨_,tick 0 0 b⟩) ?_
    intro b u h
    cases unique (tick 0 0 b) h
  | succ j ih =>
    refine .move 0 (fun b => ⟨_,tick _ _ b⟩) ?_
    intro b u h
    have e := unique (tick _ _ _) h
    rw [show u = 2*j+1 by omega]
    exact ih

theorem precise {m} (h : 2 ≤ m) (a) : opening board (2*m) a ↔ due m ≤ a := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro f
    have z := check h a
    rw [ite_eq_right f] at z
    exact trap (p.2 0 0 z) rfl
  intro u
  have z := check h a
  rw [ite_eq_left u] at z
  constructor
  · rintro (_|b)
    · exact ⟨_,z⟩
    exact ⟨_,delay h _ _⟩
  rintro (_|b) t e
  · cases unique z e
  have v := unique (delay h a b) e
  rw [show t = 2*b+1 by omega]
  exact escape _

inductive Timed : Nat → Nat → Prop
  | act {s k} (a : Nat) (total : ∀ b, ∃ r, board s a b r)
      (next : ∀ b u, board s a b (u+1) → Timed u k) : Timed s (k+1)

theorem forced {s k} (h : Timed s k) (j) (p : s = 2*j+1) : j < k := by
  induction h generalizing j with
  | @act s k a _ _ ih =>
    subst s
    cases j with
    | zero => omega
    | succ j =>
      have t := tick (j+1) a 0
      rw [show 2*(j+1)=2*j+1+1 by omega] at t
      exact Nat.succ_lt_succ (ih 0 _ t _ rfl)

theorem unbounded {m} (p : 2 ≤ m) (k) : ¬Timed (2*m) k := by
  intro h
  cases h with
  | @act _ k a _ q =>
    have e := delay p a k
    rw [show 2*(k+1)=2*k+1+1 by omega] at e
    exact Nat.lt_irrefl k (forced (q (k+1) _ e) _ rfl)

theorem price {n} (h : 256 ≤ n) :
    due (Machine.best n) ≤ stake n := by
  obtain ⟨p,e,l,b⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have v := precise (by omega : 2 ≤ Machine.best n)
  have u : score n (contest p e) (due (Machine.best n)) :=
    ⟨⟨l,Nat.le_trans cheap h⟩,_,b,(v _).mpr (Nat.le_refl _),fun j => (v j).mp⟩
  obtain ⟨m,t⟩ := ceiling n
  exact (hasPeak t ⟨_,_,u⟩).2 _ ⟨_,u⟩

theorem lower {n} (h : 256 ≤ n) :
    repeatOp PlotScale.unit (Machine.best n) n < stake n := by
  let m := Machine.best n
  have g : n < m := Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx
  have a := PlotScale.iterMono (by omega : 4 ≤ n) (show n ≤ 2*m by omega) m
  have u : 4 ≤ repeatOp PlotScale.unit m (2*m) :=
    Nat.le_trans (by omega) (PlotScale.iterBound (by omega : 4 ≤ 2*m) _)
  apply Nat.lt_of_lt_of_le _ (price h)
  change repeatOp PlotScale.unit m n < repeatOp PlotScale.unit (2*m) (2*m)
  conv => rhs; arg 2; rw [Nat.two_mul]
  rw [Reset.additive]
  exact Nat.lt_of_le_of_lt a (PlotScale.steps u (by omega : 0 < m))

end Bid

theorem fiftySeventhLarge : 256 ≤ fiftySeventhEntry :=
  Nat.le_trans fiftySixthLarge (Nat.le_of_lt fiftySeventhWins)

namespace PlotScale
theorem fiftyEighthJump :
    repeatOp unit (Machine.best fiftySeventhEntry) fiftySeventhEntry < fiftyEighthEntry :=
  Bid.lower fiftySeventhLarge
end PlotScale

theorem fiftyEighthWins : fiftySeventhEntry < fiftyEighthEntry := by
  have h := fiftySeventhLarge
  have b : fiftySeventhEntry < Machine.best fiftySeventhEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fiftySeventhEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fiftySeventhEntry))
    PlotScale.fiftyEighthJump

end
end TreeColors
