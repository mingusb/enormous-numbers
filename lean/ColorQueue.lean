import ColorEdgeTour

namespace TreeColors
open Classical
noncomputable section
namespace Queue
open Scan

def allowed (P : Nat → Prop) (i j : Nat) :=
  i ≤ j ∧ j ≤ 2*i+1 ∧ (i = j ∨ P i)
def rows (P) (k : Nat) (x : Rate) :=
  (∀ i, i < k → allowed P i (x i)) ∧
  ∀ i j, i < j → j < k → x i ≠ x j
def reliable (P) (d k : Nat) :=
  d ≤ k ∧ ∀ x, rows P k x →
    ∃ y, Agree d x y ∧ ∀ w, rows P w y
def safe (O n k) :=
  n ≤ k ∧ ∀ b, Size n b → reliable (Signals.lamp O n b) n k
def deadline (O n) := minimum (safe O n)
def table : Nat → Rate
  | 0 => id
  | j+1 => deadline (table j)
def wait (n : Nat) := table (n+1) n

end Queue

def seventySecondEntry := Queue.wait seventyFirstEntry

namespace Queue
open Machine Scan

theorem restrictions (P) : Menus (rows P) := by
  constructor
  · intro k m x y l e r
    constructor
    · intro i a
      rw [← e i a]
      exact r.1 i (by omega)
    · intro i j u v
      rw [← e j v, ← e i (by omega)]
      exact r.2 _ _ u (by omega)
  · intro i
    exact ⟨List.range (2*i+2),fun u r =>
      List.mem_range.mpr (Nat.lt_succ_of_le (r.1 i u).2.1)⟩

theorem stable {A : Type} {P : Nat → (Nat → A) → Prop}
    (t : Menus P) (d) :
    ∃ b, ∀ k, b ≤ k → ∀ x, P k x → ∃ y, Agree d x y ∧ ∀ w, P w y := by
  let bad (x : Nat → A) := ¬∃ y, Agree d x y ∧ ∀ w, P w y
  apply Classical.byContradiction
  intro no
  have a : ∀ j, ∃ m ≥ j, ∃ x, P m x ∧ bad x := by
    intro j
    apply Classical.byContradiction
    intro r
    apply no
    refine ⟨j,fun m u x v => ?_⟩
    exact Classical.byContradiction (fun e => r ⟨m,u,x,v,e⟩)
  let Q := fun (k : Nat) (x : Nat → A) => P k x ∧ (d ≤ k → bad x)
  have q : Menus Q := by
    constructor
    · intro k m x y h e p
      refine ⟨t.cut h e p.1,?_⟩
      rintro g ⟨z,l,w⟩
      exact p.2 (by omega) ⟨z,fun i u => (e i (by omega)).trans (l i u),w⟩
    · intro i
      obtain ⟨l,r⟩ := t.menu i
      exact ⟨l,fun u p => r u p.1⟩
  have un : ∀ j, ∃ m ≥ j, ∃ x, Q m x := by
    intro j
    obtain ⟨m,u,x,l,v⟩ := a j
    exact ⟨m,u,x,l,fun _ => v⟩
  obtain ⟨x,r⟩ := compactPlay q un
  exact (r d).2 (Nat.le_refl _) ⟨x,fun _ _ => rfl,fun i => (r i).1⟩

theorem optimum (O n) : safe O n (deadline O n) ∧ ∀ k, safe O n k → deadline O n ≤ k := by
  let boxes := (pool n).flatMap (fun p => (pool n).flatMap (fun e =>
    (pool n).flatMap (fun q => (pool n).map (Box.mk p e q))))
  obtain ⟨m,a⟩ := Calculus.finiteMax boxes
    (fun b k => ¬ reliable (Signals.lamp O n b) n k) (by
      intro b _
      obtain ⟨j,z⟩ := stable (restrictions (Signals.lamp O n b)) n
      exact ⟨n+j,fun k h => Nat.le_of_not_gt (fun g => h ⟨by omega,z k (by omega)⟩)⟩)
  apply minimumSpec
  refine ⟨m+n+1,by omega,?_⟩
  rintro b ⟨x,y⟩
  have v : b ∈ boxes := List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩
  exact Classical.byContradiction (fun w => Nat.not_lt_of_le (a b v _ w) (by omega))

def shifted (t i : Nat) :=
  if i < t then i+1 else if i = t then 2*t+1 else i

theorem fake (t) : rows (fun i => i ≤ t) (2*t+1) (shifted t) := by
  constructor
  · intro i _
    unfold allowed shifted
    split <;> first | omega | split <;> omega
  · intro i j a b
    unfold shifted
    split <;> split <;> first | omega | split <;> first | omega | split <;> omega

theorem rigid {x : Rate} {t : Nat} (p : ∀ k, rows (fun i => i ≤ t) k x) (i) :
    x i = i := by
  suffices h : ∀ d j, t < j+d → x j = j from h (t+1) i (by omega)
  intro d
  induction d with
  | zero =>
    intro j a
    have := (p (j+1)).1 j (by omega)
    unfold allowed at this
    omega
  | succ d ih =>
    intro j a
    have z := ((p (j+1)).1 j (by omega)).1
    by_cases q : j < x j
    · exact False.elim (((p (x j+1)).2 j (x j) q (by omega)) (ih (x j) (by omega)).symm)
    omega

theorem cutoff {d t k} (h : 0 < d) :
    reliable (fun i => i ≤ t) d k ↔ d ≤ k ∧ 2*t+2 ≤ k := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,Nat.le_of_not_gt (fun s => ?_)⟩
    have p := (restrictions _).cut (show k ≤ 2*t+1 by omega)
      (y:=shifted t) (fun _ _ => rfl) (fake t)
    obtain ⟨x,e,g⟩ := b (shifted t) p
    have r := (e 0 h).trans (rigid g 0)
    unfold shifted at r
    split at r <;> first | omega | split at r <;> omega
  · rintro ⟨a,b⟩
    refine ⟨a,fun x p => ?_⟩
    let y := fun i => if i < k then x i else i
    refine ⟨y,fun i hi => (ite_eq_left (by omega : i < k)).symm,?_⟩
    intro w
    constructor
    · intro i _
      unfold y
      split
      · exact p.1 i (by omega)
      · unfold allowed;omega
    intro i j u _
    by_cases v : j < k
    · dsimp only [y]
      rw [ite_eq_left v,ite_eq_left (by omega : i < k)]
      exact p.2 i j u v
    dsimp only [y]
    rw [ite_eq_right v]
    split
    · have := p.1 i (by omega)
      unfold allowed at this
      omega
    omega

open Expr Signals PlotScale

theorem cascade {n} (h : 256 ≤ n) (O : Rate) (a : 4 ≤ O (Machine.best n)) :
    2*Stair.layer 1 (O (Machine.best n))+2 ≤ deadline O n := by
  obtain ⟨p,e,l,s⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have z : Size n (Beacons.tall p (replace zero e) x) := by
    constructor
    · simpa only [Beacons.tall,freeze] using l
    · exact Nat.le_trans (by decide +kernel : cost Bid.proc + cost (Beacons.probe x) ≤ 256) h
  have q := (optimum O n).1.2 _ z
  rw [pulse s O a] at q
  exact ((cutoff (by omega : 0 < n)).mp q).2

theorem high {n} (h : 256 ≤ n) (j) : repeatOp Machine.best j n ≤ table j n := by
  induction j generalizing n with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have b := Beacons.base h
    have z : 256 ≤ Machine.best n := by omega
    have u := ih z
    have g := enough z j
    have v : 4 ≤ table j (Machine.best n) := by omega
    have p := cascade h (table j) v
    have a := Stair.grows 1 _ v
    rw [Vectors.turn,table]
    omega

theorem lower {n} (h : 256 ≤ n) :
    repeatOp unit (depth n) n < wait n := by
  have b := Beacons.base h
  have z : 256 ≤ Machine.best n := by omega
  have u := high z n
  have g := enough z n
  have v : 4 ≤ table n (Machine.best n) := by omega
  have e : depth n = repeatOp Machine.best n (Machine.best n) := Vectors.turn _ _ _
  have k := Stair.mono 1 _ _ (by omega : 4 ≤ depth n) (by rw [e]; exact u)
  have w : Stair.layer 1 (table n (Machine.best n)) < wait n := by
    have := cascade h (table n) v
    rw [wait,table]
    omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans (iterMono (by omega : 4 ≤ n) (by omega) _) k) w
end Queue

theorem seventyFirstLarge : 256 ≤ seventyFirstEntry :=
  Nat.le_trans seventiethLarge (Nat.le_of_lt seventyFirstWins)

namespace PlotScale
theorem seventySecondJump :
    repeatOp unit (Signals.depth seventyFirstEntry) seventyFirstEntry < seventySecondEntry :=
  Queue.lower seventyFirstLarge
end PlotScale

theorem seventySecondWins : seventyFirstEntry < seventySecondEntry := by
  have h := seventyFirstLarge
  have b : seventyFirstEntry ≤ Signals.depth seventyFirstEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth seventyFirstEntry))
    PlotScale.seventySecondJump

end
end TreeColors
