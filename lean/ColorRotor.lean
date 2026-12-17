import ColorPrefixOrder

namespace TreeColors
open Classical
noncomputable section
namespace PrefixOrder
open Query Machine Scan

def rotor (k : Nat) : Map := fun x i =>
  if i < k ∧ ones x i = 0 then !x i else x i
def rest (x : Tape) : Tape := fun i => x (i+1)
def pad (x : Tape) : Tape
  | 0 => false
  | i+1 => x i

theorem split (x i) : ones x (i+1) = (x 0).toNat + ones (rest x) i := by
  induction i with
  | zero => simp [ones]
  | succ i h => rw [ones,h,ones,Nat.add_assoc];rfl

theorem bit (k x) : rotor (k+1) x 0 = !(x 0) := by simp [rotor,ones]
theorem part (k x) :
    rest (rotor (k+1) x) = if x 0 then rest x else rotor k (rest x) := by
  funext i
  change rotor (k+1) x (i+1) = _
  cases h : x 0 <;> simp [rotor,split,h,rest]

theorem pair (k x) :
    rest (rotor (k+1) (rotor (k+1) x)) = rotor k (rest x) := by
  rw [part,part,bit]
  cases x 0 <;> rfl

theorem pairs (k t x) :
    let y := repeatOp (rotor (k+1)) (2*t) x
    y 0 = x 0 ∧ rest y = repeatOp (rotor k) t (rest x) := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    dsimp only at ih ⊢
    rw [Nat.mul_succ,repeatOp,repeatOp,bit,bit,Bool.not_not,ih.1,pair,ih.2]
    exact ⟨rfl,rfl⟩

theorem exactOrder (k : Nat) : order (rotor k) (2^k) := by
  induction k with
  | zero =>
    refine ⟨by decide,?_,fun _ p _ => p⟩
    intro x
    change rotor 0 x = x
    funext i
    simp [rotor]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    have p := ih.1
    refine ⟨by omega,?_,?_⟩
    · intro x
      have u := pairs k (2^k) x
      funext i
      cases i with
      | zero => exact u.1
      | succ i => exact congrFun (u.2.trans (ih.2.1 _)) i
    intro t q a
    by_cases z : t = 2*(t/2)
    · have r : fixes (rotor k) (t/2) := by
        intro x
        have e := (pairs k (t/2) (pad x)).2
        rw [← z,a] at e
        exact e.symm
      have := ih.2.2 _ (by omega) r
      omega
    have u := congrFun (a (fun _ => false)) 0
    rw [show t = 2*(t/2)+1 by omega,repeatOp,bit,(pairs _ _ _).1] at u
    contradiction

open Machine.Expr PlotScale

def width (m) := Stair.layer 1 (Stair.layer 1 m)
def check := test z (Beacons.probe (call x zero x)) (inc zero)

theorem gates {p e m n} (s : Eval p e n 0 0 m) (a : 4 ≤ m) :
    move n ⟨p,e,Bid.proc,check⟩ = rotor (width m) := by
  have w : 4 ≤ Stair.layer 1 m := Nat.le_trans a (Nat.le_of_lt (Stair.grows _ _ a))
  funext v i
  have t : Eval Bid.proc (call x zero x) m (i+1) (ones v i) (Stair.layer 1 m) :=
    .run .vx .lit .vx (Bid.outer a _)
  have y : Eval Bid.proc (Beacons.probe (call x zero x)) m (i+1) (ones v i) (i+1-width m) :=
    .run .lit (.up .vy) (.run t .lit t (Bid.outer w _)) (Bid.sub _ _)
  have d : Eval Bid.proc check m (i+1) (ones v i) 0 ↔ i < width m ∧ ones v i = 0 := by
    cases j : ones v i with
    | zero =>
      rw [j] at y
      constructor
      · intro q
        have u := unique q (.yes .vz y)
        omega
      intro g
      rw [Nat.sub_eq_zero_of_le g.1] at y
      exact .yes .vz y
    | succ j =>
      constructor
      · intro q
        cases unique q (.no .vz (.up .lit))
      intro h
      omega
  have c : (∃ l, Eval p e n 0 0 l ∧ Eval Bid.proc check l (i+1) (ones v i) 0) ↔
      i < width m ∧ ones v i = 0 := by
    constructor
    · rintro ⟨l,u,j⟩
      obtain rfl := unique u s
      exact d.mp j
    intro q
    exact ⟨_,s,d.mpr q⟩
  simp only [move,rotor,c]

theorem high {n} (h : 256 ≤ n) : candidate n (2^width (Machine.best n)) := by
  obtain ⟨p,e,l,b⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have g := Beacons.base h
  refine ⟨⟨p,e,Bid.proc,check⟩,⟨l,Nat.le_trans
    (by decide +kernel : cost Bid.proc + cost check ≤ 256) h⟩,?_⟩
  rw [gates b (by omega)]
  exact exactOrder _

theorem attained {n} (h : 256 ≤ n) : Peak (candidate n) (largest n) := by
  obtain ⟨_,v⟩ := bounded n
  exact hasPeak v ⟨_,high h⟩

theorem form {n} (h : 256 ≤ n) : ∃ j : Nat, largest n = 2^j := by
  obtain ⟨b,_,e⟩ := (attained h).1
  exact power (normal n b) e

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (Machine.best n) n < largest n := by
  have g := Beacons.base h
  have m := Stair.grows 1 (Machine.best n) (by omega)
  have t := iterMono (by omega : 4 ≤ n) (Nat.le_of_lt g) (Machine.best n)
  have a : Stair.layer 1 (Machine.best n) < width (Machine.best n) := Stair.grows _ _ (by omega)
  exact Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_of_le_of_lt t a) Nat.lt_two_pow_self)
    ((attained h).2 _ (high h))
end PrefixOrder

theorem sixtySecondLarge : 256 ≤ sixtySecondEntry :=
  Nat.le_trans sixtyFirstLarge (Nat.le_of_lt sixtySecondWins)

namespace PlotScale
theorem sixtyThirdJump :
    repeatOp unit (Machine.best sixtySecondEntry) sixtySecondEntry < sixtyThirdEntry :=
  PrefixOrder.lower sixtySecondLarge
end PlotScale

theorem sixtyThirdWins : sixtySecondEntry < sixtyThirdEntry := by
  have h := sixtySecondLarge
  have b := Beacons.base h
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best sixtySecondEntry))
    PlotScale.sixtyThirdJump

end
end TreeColors
