import ColorChart

namespace TreeColors
open Classical
noncomputable section
namespace Echo
open Machine Scan OpenSet

def visit : Nat → (Nat → Prop) → Rate → Prop
  | 0,P,_ => P 0
  | k+1,P,x => ∀ b, ∃ j, b ≤ j ∧ visit k (fun t => P (x (j+2)+t)) x

def test (O : Rate) (n : Nat) (b : Box) (x : Rate) :=
  visit n (fun t => ∃ r, Eval b.p b.e n (x 0) 0 r ∧
    Eval b.q b.d (O r) (x 1) t 0) x

def valid (O n) (f : Rate) :=
  Increases f ∧ ∀ b, Size n b → same (test O n b) f
def least (O n) := minimum (fun k => ∃ f, valid O n f ∧ f 1 = k)
def series : Nat → Rate
  | 0 => id
  | j+1 => least (series j)
def result (n : Nat) := series (n+1) n

end Echo

def seventyFifthEntry := Echo.result seventyFourthEntry

namespace Echo
open Machine Scan OpenSet Borels

theorem every {F : Nat → Event} (u : ∀ i, Code (F i)) : Code (fun x => ∀ i, F i x) := by
  have a := Code.neg (Code.union (F:=fun i x => ¬F i x) (fun i => Code.neg (u i)))
  simpa using a

theorem measurable (k : Nat) (P : Rate → Nat → Prop)
    (h : ∃ r, ∀ x y, Agree r x y → ∀ t, P x t = P y t) :
    Code (fun x => visit k (P x) x) := by
  induction k generalizing P with
  | zero =>
    obtain ⟨r,u⟩ := h
    exact Code.basic (fun x a => ⟨r,fun y g => Eq.mp (u x y g 0) a⟩)
  | succ k ih =>
    obtain ⟨r,u⟩ := h
    simp only [visit]
    apply every
    intro b
    apply Code.union
    intro j
    by_cases e : b ≤ j
    · simp only [e,true_and]
      apply ih (fun x t => P x (x (j+2)+t))
      refine ⟨r+j+3,?_⟩
      intro x y a t
      rw [a (j+2) (by omega),u x y (fun i w => a i (by omega))]
    simp only [e,false_and]
    exact Code.basic (fun _ z => False.elim z)

theorem coded (O n b) : Code (test O n b) := by
  unfold test
  apply measurable
  refine ⟨2,?_⟩
  intro x y p t
  rw [p 0 (by decide),p 1 (by decide)]

theorem chosen (O n) : ∃ f, valid O n f ∧ f 1 = least O n := by
  let l := pool n
  let boxes := l.flatMap (fun p => l.flatMap (fun e =>
    l.flatMap (fun q => l.map (Box.mk p e q))))
  have tests (b) (s : Size n b) : test O n b ∈ boxes.map (test O n) := by
    obtain ⟨u,v⟩ := s
    refine List.mem_map.mpr ⟨b,?_,rfl⟩
    exact List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
        ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩
  obtain ⟨x,p,t⟩ := Borels.ramsey (boxes.map (test O n)) (by
    intro P q
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp q
    exact coded O n b)
  have u : valid O n x := ⟨p,fun b s => t _ (tests b s)⟩
  exact (minimumSpec (P:=fun k => ∃ f, valid O n f ∧ f 1=k) ⟨_,x,u,rfl⟩).1

theorem always (k x P) (q : Prop) (h : ∀ t, P t ↔ q) : visit k P x ↔ q := by
  induction k generalizing P with
  | zero => exact h 0
  | succ k ih =>
    constructor
    · intro a
      obtain ⟨j,_,b⟩ := a 0
      exact (ih _ (fun t => h (x (j+2)+t))).mp b
    exact fun a b => ⟨b,Nat.le_refl _,(ih _ (fun t => h (x (b+2)+t))).mpr a⟩

open Expr Signals PlotScale

theorem jump {n} (h : 256 ≤ n) (O : Rate) (a : 4 ≤ O (Machine.best n)) :
    Stair.layer 1 (O (Machine.best n)) < least O n := by
  obtain ⟨p,e,l,s⟩ := (bestSpec (by omega : 2 ≤ n)).1
  obtain ⟨f,v,w⟩ := chosen O n
  have z : Size n (Beacons.tall p (replace zero e) x) := by
    constructor
    · simpa only [Beacons.tall,freeze] using l
    · exact Nat.le_trans (by decide +kernel : cost Bid.proc + cost (Beacons.probe x) ≤ 256) h
  have q := v.2 _ z
  have r : test O n (Beacons.tall p (replace zero e) x) =
      fun y => y 1 ≤ Stair.layer 1 (O (Machine.best n)) := by
    funext y
    apply propext
    unfold test
    apply always
    intro t
    have u : Eval p (replace zero e) n (y 0) 0 (Machine.best n) := (replaceRun .lit e _).mpr s
    have g : Eval Bid.proc (Beacons.probe x) (O (Machine.best n)) (y 1) t
        (y 1-Stair.layer 1 (O (Machine.best n))) :=
      .run .lit (.up .vy) (.run .vx .lit .vx (Bid.outer a _)) (Bid.sub _ _)
    constructor
    · rintro ⟨b,c,d⟩
      obtain rfl := Machine.unique c u
      exact Nat.le_of_sub_eq_zero (Machine.unique g d)
    intro m
    rw [Nat.sub_eq_zero_of_le m] at g
    exact ⟨_,u,g⟩
  rw [r] at q
  rw [← w]
  exact Beacons.forced v.1 (fun _ => Stair.layer 1 (O (Machine.best n))) q 0

theorem dominating {n} (h : 256 ≤ n) (j) :
    repeatOp (Stair.layer 1) j (repeatOp Machine.best j n) ≤ series j n := by
  induction j generalizing n with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have b := Beacons.base h
    have z : 256 ≤ Machine.best n := by omega
    have k := ih z
    have g := enough z j
    have e := Stair.iterUp (Stair.grows 1) (Nat.le_trans (by omega : 4 ≤ Machine.best n) g) j
    have v : 4 ≤ series j (Machine.best n) := by omega
    rw [Vectors.turn Machine.best,repeatOp]
    exact Nat.le_trans (Stair.mono 1 _ _ (by omega) k) (Nat.le_of_lt (jump h (series j) v))

def depthMax (n) := repeatOp (Stair.layer 1) n (Signals.depth n)

theorem deep {n} (h : 256 ≤ n) : Signals.depth n < depthMax n := by
  have a : n ≤ Signals.depth n := enough h _
  have b := Stair.iterUp (Stair.grows 1) (by omega : 4 ≤ Signals.depth n) n
  unfold depthMax;omega

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (depthMax n) n < result n := by
  have b := Beacons.base h
  have z : 256 ≤ Machine.best n := by omega
  have a : n ≤ Signals.depth n := enough h _
  have g := deep h
  have l : depthMax n ≤ series n (Machine.best n) := by
    rw [depthMax,Signals.depth,Vectors.turn]
    exact dominating z n
  exact Nat.lt_of_le_of_lt (iterMono (by omega) (by omega) _)
    (Nat.lt_of_le_of_lt (Stair.mono 1 (depthMax n) _ (by omega) l)
      (jump h (series n) (by omega)))
end Echo

theorem seventyFourthLarge : 256 ≤ seventyFourthEntry :=
  Nat.le_trans seventyThirdLarge (Nat.le_of_lt seventyFourthWins)

namespace PlotScale
theorem seventyFifthJump :
    repeatOp unit (Echo.depthMax seventyFourthEntry) seventyFourthEntry < seventyFifthEntry :=
  Echo.lower seventyFourthLarge
end PlotScale

theorem seventyFifthWins : seventyFourthEntry < seventyFifthEntry := by
  have h := seventyFourthLarge
  have a : seventyFourthEntry ≤ Signals.depth seventyFourthEntry := Signals.enough h _
  have b := Echo.deep h
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Echo.depthMax seventyFourthEntry))
    PlotScale.seventyFifthJump

end
end TreeColors
