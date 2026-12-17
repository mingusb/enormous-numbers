import ColorQuery
import ColorMachineScale

/-! Optimize over all adaptive decision trees before maximizing over
total controllers. The program budget applies separately to the starter
and to the transition program. -/
namespace TreeColors
open Classical
noncomputable section
namespace Scan
open Query Machine

structure Box where
  p : Expr
  e : Expr
  q : Expr
  d : Expr

def Size (n : Nat) (b : Box) :=
  cost b.p + cost b.e ≤ n ∧ cost b.q + cost b.d ≤ n

def read (b : Box) (x : Tape) (i s r : Nat) := Eval b.q b.d s (x i).toNat i r

/-- A transition yielding 0 or 1 stops. With r+2 the next state is r. -/
inductive Walk (b : Box) (x : Tape) : Nat → Nat → Bool → Prop
  | off {i s} : read b x i s 0 → Walk b x i s false
  | on {i s} : read b x i s 1 → Walk b x i s true
  | move {i s r v} : read b x i s (r+2) → Walk b x (i+1) r v → Walk b x i s v

def Computes (n : Nat) (b : Box) (f : Tape → Bool) :=
  ∃ s, Eval b.p b.e n 0 0 s ∧ ∀ x, Walk b x 0 s (f x)

def Score (n : Nat) (b : Box) (k : Nat) :=
  Size n b ∧ ∃ f, Computes n b f ∧ Optimal f k

def best (n : Nat) := peak (fun k => ∃ b, Score n b k)

end Scan

def ninthEntry := Scan.best eighthEntry

namespace Scan
open Query Machine

theorem uniqueWalk {b x i s v} (h : Walk b x i s v) :
    ∀ {u}, Walk b x i s u → v = u := by
  induction h with
  | off p =>
    intro _ t
    cases t with
    | off => rfl
    | on q | move q _ => cases unique p q
  | on p =>
    intro _ t
    cases t with
    | on => rfl
    | off q | move q _ => cases unique p q
  | move p _ ih =>
    intro _ t
    cases t with
    | off q | on q => cases unique p q
    | move q u =>
      have eq := Nat.add_right_cancel (unique p q)
      subst_vars
      exact ih u

theorem pointwise {b x i s v} (h : Walk b x i s v) :
    ∃ k, ∀ y, Agree k x y → Walk b y i s v := by
  induction h with
  | @off i s p =>
    refine ⟨i+1,fun y e => .off ?_⟩
    unfold read
    rw [← e i (Nat.lt_succ_self i)]
    exact p
  | @on i s p =>
    refine ⟨i+1,fun y e => .on ?_⟩
    unfold read
    rw [← e i (Nat.lt_succ_self i)]
    exact p
  | @move i s r v p _ ih =>
    obtain ⟨k,u⟩ := ih
    refine ⟨i+1+k,fun y e => .move (r:=r) ?_ (u y (fun j a => e j (by omega)))⟩
    unfold read
    rw [← e i (by omega)]
    exact p

theorem finiteDepth {n b f} (h : Computes n b f) : ∃ k, Optimal f k := by
  apply attainable
  obtain ⟨_,_,q⟩ := h
  intro x
  obtain ⟨k,r⟩ := pointwise (q x)
  exact ⟨k,fun y e => uniqueWalk (r y e) (q y)⟩

theorem sameScore {n b i j} (p : Score n b i) (q : Score n b j) : i = j := by
  obtain ⟨_,f,⟨s,a,u⟩,l⟩ := p
  obtain ⟨_,g,⟨t,c,v⟩,r⟩ := q
  have e := unique a c
  subst t
  have w : f = g := funext (fun x => uniqueWalk (u x) (v x))
  subst g
  exact Nat.le_antisymm (l.2 _ r.1) (r.2 _ l.1)

theorem bounded (n : Nat) : ∃ m, ∀ k, (∃ b, Score n b k) → k ≤ m := by
  let l := pool n
  let boxes := l.flatMap (fun p => l.flatMap (fun e =>
    l.flatMap (fun q => l.map (Box.mk p e q))))
  obtain ⟨m,q⟩ := boundOn boxes (Score n) (fun _ _ _ => sameScore)
  refine ⟨m,?_⟩
  rintro k ⟨b,p⟩
  obtain ⟨u,v⟩ := p.1
  apply q b _ k p
  exact List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩

theorem exactBest {n : Nat} (h : 2 ≤ n) :
    Peak (fun k => ∃ b, Score n b k) (best n) := by
  obtain ⟨m,v⟩ := bounded n
  apply hasPeak v
  let b : Box := ⟨.zero,.zero,.zero,.zero⟩
  have u : Computes n b (fun _ => false) :=
    ⟨0,.lit,fun _ => .off .lit⟩
  obtain ⟨i,e⟩ := finiteDepth u
  exact ⟨i,b,⟨h,h⟩,_,u,e⟩

/-- A fixed transition starts a countdown when the first bit is zero,
returns true on seeing a one, and returns false on expiration. -/
def scanner : Expr :=
  .test .y
    (.test .z (.inc (.inc (.call .x .zero .x))) (.test .x .zero (.inc .x)))
    (.inc .zero)

def device (p e : Expr) : Box := ⟨p,e,routine,scanner⟩

theorem overhead : cost routine + cost scanner ≤ 64 := by decide +kernel

def seen (x : Tape) (i : Nat) : Nat → Bool
  | 0 => false
  | t+1 => x i || seen x (i+1) t

theorem countDown (p e : Expr) (x : Tape) (i s : Nat) :
    Walk (device p e) x (i+1) s (seen x (i+1) (s+1)) := by
  induction s generalizing i with
  | zero =>
    rw [seen]
    cases r : x (i+1) with
    | false =>
      apply Walk.off
      unfold read
      rw [r]
      exact .yes .vy (.no .vz (.yes .vx .lit))
    | true =>
      apply Walk.on
      unfold read
      rw [r]
      exact .no .vy (.up .lit)
  | succ s ih =>
    rw [seen]
    cases r : x (i+1) with
    | false =>
      refine Walk.move (r:=s) ?_ (ih _)
      unfold read
      rw [r]
      exact .yes .vy (.no .vz (.no .vx (.up .vx)))
    | true =>
      apply Walk.on
      unfold read
      rw [r]
      exact .no .vy (.up .lit)

theorem window {n s p e} (l : 4 ≤ s) (w : Eval p e n 0 0 s) :
    Computes n (device p e)
      (fun x => seen x 0 (repeatOp PlotScale.unit s s + 2)) := by
  refine ⟨s,w,fun x => ?_⟩
  change Walk _ x 0 s (seen x 0 (repeatOp PlotScale.unit s s + 1 + 1))
  rw [seen]
  cases r : x 0 with
  | true =>
    apply Walk.on
    unfold read
    rw [r]
    exact .no .vy (.up .lit)
  | false =>
    refine Walk.move ?_ (countDown p e x 0 (repeatOp PlotScale.unit s s))
    unfold read
    rw [r]
    exact .yes .vy (.yes .vz (.up (.up (.run .vx .lit .vx (outerRun l s)))))

theorem onBlank (i t : Nat) : seen Blank i t = false := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [seen,ih]; rfl

theorem onOne (i j t : Nat) (a : i ≤ j) (b : j < i+t) :
    seen (One j) i t = true := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    rw [seen]
    by_cases e : i = j
    · simp [Query.One,e]
    rw [ih (i+1) (by omega) (by omega)]
    exact Bool.or_true _

theorem seenAgree (x y : Tape) (i k : Nat) (h : Agree (i+k) x y) :
    seen x i k = seen y i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [seen,seen,h i (by omega),ih (i+1) (fun j l => h j (by omega))]

/-- Even arbitrary adaptive random access cannot save one query
in the worst case for this particular function. -/
theorem optimalOR (k : Nat) : Optimal (fun x => seen x 0 k) k := by
  constructor
  · have h : Uniform (fun x => seen x 0 k) k :=
      fun x y e => seenAgree x y 0 k (fun j l => e j (by omega))
    exact ⟨_,tableOK h,tableHeight _ _⟩
  rintro _ ⟨t,e,rfl⟩
  apply sensitive
  intro j l
  rw [e,e]
  change seen Blank 0 k ≠ seen (Query.One j) 0 k
  rw [onBlank,onOne 0 j k (Nat.zero_le _) (by omega)]
  decide

theorem lower {n} (a : 64 ≤ n) :
    let m := Machine.best n
    repeatOp PlotScale.unit m m + 2 ≤ best n := by
  have h : 2 ≤ n := by omega
  obtain ⟨p,e,b,w⟩ := (bestSpec h).1
  have high : n < Machine.best n :=
    exceed (p:=.zero) (e:=.x) (show 1 + 1 < n by omega) .vx
  exact (exactBest h).2 _ ⟨device p e,⟨b,Nat.le_trans overhead a⟩,
    _,window (by omega : 4 ≤ Machine.best n) w,optimalOR _⟩

end Scan

theorem eighthLarge : 64 ≤ eighthEntry :=
  Nat.le_trans PlotScale.baseLarge (Nat.le_of_lt eighthWins)

namespace PlotScale

theorem iterMono {m n} (l : 4 ≤ m) (h : m ≤ n) (i : Nat) :
    repeatOp unit i m ≤ repeatOp unit i n := by
  induction i with
  | zero => exact h
  | succ i ih => exact monotone (iterBound l i) ih

theorem scanJump {n} (h : 64 ≤ n) :
    repeatOp unit (Machine.best n) n < Scan.best n := by
  have r : n < Machine.best n :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx
  have s := iterMono (by omega : 4 ≤ n) (Nat.le_of_lt r) (Machine.best n)
  have v := Scan.lower h
  dsimp only at v
  omega

theorem ninthJump : repeatOp unit (Machine.best eighthEntry) eighthEntry < ninthEntry :=
  scanJump eighthLarge

end PlotScale

theorem ninthWins : eighthEntry < ninthEntry := by
  have b := eighthLarge
  have t : eighthEntry < Machine.best eighthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < eighthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega : 4 ≤ eighthEntry)
    (Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 0 < 64) b) t)) PlotScale.ninthJump

end
end TreeColors
