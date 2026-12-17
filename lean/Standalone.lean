import Init

/- TreeColors.lean -/
/-!
# First appearances in a tree game

The vertices are well-founded trees, with arbitrary small branching.
A position consists of a finite tuple of vertices. Its initial color
records which pairs match and which point to one another. A move
prepends any vertex. At each new depth record the set of colors
obtainable after one move, in addition to the initial color.

On the sequence of finite staircases, set bit n exactly when the
staircase at n has a color that has never occurred before.
-/

namespace TreeColors
open Classical
noncomputable section

structure Tree : Type 1 where
  branches : Type
  child : branches → Tree

/-- Order and duplicate branches are invisible to the players. -/
def twin : Tree → Tree → Prop
  | ⟨_,f⟩, ⟨_,g⟩ =>
    (∀ i, ∃ j, twin (f i) (g j)) ∧ (∀ j, ∃ i, twin (f i) (g j))

def edge (a b : Tree) := ∃ j, twin a (b.child j)

def stair (n : Nat) : Tree := ⟨Fin n, fun i => stair i.val⟩
termination_by n
decreasing_by exact i.isLt

abbrev Scene := Nat → Tree

def add (x : Tree) (s : Scene) : Scene
  | 0 => x
  | n+1 => s n

abbrev Board (k : Nat) := Fin k → Fin k → Prop × Prop

def board (k : Nat) (s : Scene) : Board k :=
  fun i j => (twin (s i.val) (s j.val), edge (s i.val) (s j.val))

def Palette : Nat → Nat → Type
  | 0,k => Board k
  | d+1,k => Board k × (Palette d (k+1) → Prop)

def color : (d k : Nat) → Scene → Palette d k
  | 0,k,s => board k s
  | d+1,k,s => (board k s, fun c => ∃ x, color d (k+1) (add x s) = c)

def shade (d n : Nat) : Palette d 1 := color d 1 (fun _ => stair n)

/- Finiteness, proved using only the standard Lean prelude. -/
def Covered (A : Type) := ∃ xs : List A, ∀ x, x ∈ xs

private theorem pairs {A B : Type} (a : Covered A) (b : Covered B) : Covered (A × B) := by
  obtain ⟨xs,u⟩ := a
  obtain ⟨ys,v⟩ := b
  refine ⟨xs.flatMap (fun x => ys.map (Prod.mk x)),?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,u x,List.mem_map.mpr ⟨y,v y,rfl⟩⟩

private theorem maps {A B : Type} [Inhabited B] (a : Covered A) (b : Covered B) :
    Covered (A → B) := by
  obtain ⟨xs,u⟩ := a
  obtain ⟨ys,v⟩ := b
  have gen (l : List A) : ∃ fs : List (A → B), ∀ f : A → B,
      ∃ g ∈ fs, ∀ x ∈ l, g x = f x := by
    induction l with
    | nil => exact ⟨[default],fun _ => ⟨default,by simp,by simp⟩⟩
    | cons x l ih =>
      obtain ⟨fs,w⟩ := ih
      let put := fun (g : A → B) (z : B) (t : A) => if t = x then z else g t
      refine ⟨fs.flatMap (fun g => ys.map (put g)),fun f => ?_⟩
      obtain ⟨g,e,h⟩ := w f
      refine ⟨put g (f x),List.mem_flatMap.mpr ⟨g,e,List.mem_map.mpr ⟨_,v (f x),rfl⟩⟩,?_⟩
      intro t ht
      by_cases eq : t = x
      · simp [put,eq]
      · exact (ite_eq_right eq).trans (h t ((List.mem_cons.mp ht).resolve_left eq))
  obtain ⟨fs,w⟩ := gen xs
  refine ⟨fs,fun f => ?_⟩
  obtain ⟨g,e,h⟩ := w f
  exact (show g = f from funext fun x => h x (u x)) ▸ e

private theorem flags : Covered Prop := by
  refine ⟨[True,False],fun t => ?_⟩
  by_cases h : t <;> simp [h]

private theorem boards (k : Nat) : Covered (Board k) := by
  have a : Covered (Fin k) := ⟨List.ofFn id,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩
  exact maps a (maps a (pairs flags flags))

theorem finiteColors (d k : Nat) : Covered (Palette d k) := by
  induction d generalizing k with
  | zero => exact boards k
  | succ d ih => exact pairs (boards k) (maps (ih (k+1)) flags)

def Complete {A : Type} (f : Nat → A) (b : Nat) :=
  ∀ n, ∃ i < b, f i = f n

theorem completion {A : Type} (a : Covered A) (f : Nat → A) : ∃ b, Complete f b := by
  have aux (l : List A) : ∃ b, ∀ n, f n ∈ l → ∃ i < b, f i = f n := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons x l ih =>
      obtain ⟨b,h⟩ := ih
      by_cases seen : ∃ t, f t = x
      · obtain ⟨t,z⟩ := seen
        refine ⟨b+t+1,fun n hn => ?_⟩
        rcases List.mem_cons.mp hn with e | e
        · exact ⟨t,by omega,z.trans e.symm⟩
        obtain ⟨i,r,y⟩ := h n e
        exact ⟨i,by omega,y⟩
      exact ⟨b,fun n hn => h n ((List.mem_cons.mp hn).resolve_left (fun e => seen ⟨n,e⟩))⟩
  obtain ⟨xs,w⟩ := a
  obtain ⟨b,h⟩ := aux xs
  exact ⟨b,fun n => h n (w _)⟩

def fresh (d n : Nat) := ∀ i < n, shade d i ≠ shade d n

def prefixSum (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum d n + if fresh d n then 2^n else 0

theorem later {d b : Nat} (h : Complete (shade d) b) (n : Nat) (l : b ≤ n) :
    ¬fresh d n := by
  obtain ⟨i,p,q⟩ := h n
  exact fun u => u i (Nat.lt_of_lt_of_le p l) q

theorem stable {d b : Nat} (h : Complete (shade d) b) (n : Nat) (l : b ≤ n) :
    prefixSum d n = prefixSum d b := by
  induction l with
  | refl => rfl
  | step l ih => rw [prefixSum,ite_eq_right (later h _ l),Nat.add_zero,ih]

def limit (d : Nat) := choose (completion (finiteColors d 1) (shade d))

theorem finalPrefix (d : Nat) : Complete (shade d) (limit d) :=
  choose_spec (completion (finiteColors d 1) (shade d))

/-- An ordinary natural number, uniquely determined by the colors. -/
def mask (d : Nat) := prefixSum d (limit d)

theorem independent {d b : Nat} (h : Complete (shade d) b) :
    mask d = prefixSum d b := by
  unfold mask
  rcases Nat.le_total b (limit d) with p|p
  · exact stable h _ p
  exact (stable (finalPrefix d) _ p).symm

theorem prefixGrows (d : Nat) {m n : Nat} (l : m ≤ n) :
    prefixSum d m ≤ prefixSum d n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [prefixSum]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem bitBound {d n : Nat} (h : fresh d n) : 2^n ≤ mask d := by
  have stop : n < limit d := Nat.lt_of_not_ge (fun le => later (finalPrefix d) n le h)
  apply Nat.le_trans _ (prefixGrows d (show n+1 ≤ limit d from stop))
  rw [prefixSum,ite_eq_left h]
  exact Nat.le_add_left ..

theorem sameBoard {d k : Nat} {s t : Scene} (h : color d k s = color d k t) :
    board k s = board k t := by
  cases d with
  | zero => exact h
  | succ => exact congrArg Prod.fst h

theorem reply {d k : Nat} {s t : Scene} (h : color (d+1) k s = color (d+1) k t)
    (x : Tree) : ∃ y, color d (k+1) (add y t) = color d (k+1) (add x s) := by
  have eq := congrFun (congrArg Prod.snd h) (color d (k+1) (add x s))
  exact Eq.mp eq ⟨x,rfl⟩

/-- The entry uses a single game, with one round per 512-bit word. -/
def entry : Nat := mask (2^512)

end
end TreeColors

/- ColorDiagonal.lean -/
/-!
# Diagonal jumps on growth functions

A parameter selects the number of levels *and* how many times the
operation that constructs the hierarchy is itself repeated.
-/

namespace TreeColors
open Classical
noncomputable section

theorem twinSelf (a : Tree) : twin a a := by
  induction a with
  | mk _ f ih =>
    rw [twin]
    exact ⟨fun i => ⟨i,ih i⟩,fun i => ⟨i,ih i⟩⟩

theorem twinFlip {a b : Tree} (h : twin a b) : twin b a := by
  induction a generalizing b with
  | mk _ f ih =>
    cases b with
    | mk _ g =>
      rw [twin] at h ⊢
      constructor
      · intro j
        obtain ⟨i,r⟩ := h.2 j
        exact ⟨i,ih i r⟩
      intro i
      obtain ⟨j,r⟩ := h.1 i
      exact ⟨j,ih i r⟩

theorem twinChain {a b c : Tree} (h : twin a b) (l : twin b c) : twin a c := by
  induction a generalizing b c with
  | mk _ f ih =>
    cases b with
    | mk _ g =>
      cases c with
      | mk _ p =>
        rw [twin] at h l ⊢
        constructor
        · intro i
          obtain ⟨j,r⟩ := h.1 i
          obtain ⟨k,s⟩ := l.1 j
          exact ⟨k,ih i r s⟩
        intro k
        obtain ⟨j,s⟩ := l.2 k
        obtain ⟨i,r⟩ := h.2 j
        exact ⟨i,ih i r s⟩

theorem descend {a : Tree} {n : Nat} (h : twin a (stair n)) {i : Nat} (l : i < n) :
    edge (stair i) a := by
  cases a with
  | mk _ f =>
    rw [stair,twin] at h
    obtain ⟨j,u⟩ := h.2 ⟨i,l⟩
    exact ⟨j,twinFlip u⟩

theorem stepDown {a b : Tree} {n : Nat} (h : twin a (stair n)) (l : edge b a) :
    ∃ i < n, twin b (stair i) := by
  cases a with
  | mk _ f =>
    obtain ⟨j,r⟩ := l
    rw [stair,twin] at h
    obtain ⟨i,t⟩ := h.1 j
    exact ⟨i.val,i.isLt,twinChain r t⟩

/-- A player can force the other side to descend one step at a time. -/
theorem distinguish {d i k : Nat} {s t : Scene} (a : twin (s 0) (stair d))
    (b : twin (t 0) (stair i)) (l : i < d) (p : 0 < k) :
    color d k s ≠ color d k t := by
  induction d generalizing i k s t with
  | zero => omega
  | succ d ih =>
    intro eq
    obtain ⟨y,r⟩ := reply eq (stair d)
    have cell := congrFun (congrFun (sameBoard r) ⟨0,by omega⟩) ⟨1,by omega⟩
    have step : edge y (t 0) ↔ edge (stair d) (s 0) := Iff.of_eq (congrArg Prod.snd cell)
    obtain ⟨j,u,v⟩ := stepDown b (step.mpr (descend a (by omega)))
    exact ih (s:=add (stair d) s) (t:=add y t) (twinSelf _) v
      (show j<d by omega) (Nat.succ_pos k) r.symm

theorem maskGrowth (d : Nat) : 2^d ≤ mask d := by
  apply bitBound
  intro i l eq
  exact distinguish (s:=fun _ => stair d) (t:=fun _ => stair i)
    (twinSelf _) (twinSelf _) l (k:=1) (by decide) eq.symm

abbrev Rate := Nat → Nat
abbrev Operator := Rate → Rate

def repeatOp {α : Type} (T : α → α) : Nat → α → α
  | 0,x => x
  | n+1,x => T (repeatOp T n x)

/-- Repeat a numerical rule, using the input to determine the length. -/
def promote (f : Rate) (n : Nat) := repeatOp f (n+2) n

/-- A rule for creating new operators. The number of applications of
T depends on f's own output. Feed the resulting function its own value. -/
def jump (T : Operator) (f : Rate) (n : Nat) :=
  let g := repeatOp T (f n) f
  g (g n)

/-- Repeat the operator transformation itself. -/
def stage (r : Nat) : Operator := repeatOp jump r promote

def diagonal (f : Rate) (n : Nat) := stage (f n) f n

def secondEntry := diagonal mask (2^512)

def Grows (f : Rate) := ∀ n, 2^n ≤ f n
def Improves (T : Operator) := ∀ f, Grows f → ∀ n, f n < T f n

theorem rises {f : Rate} (h : Grows f) (n : Nat) : n < f n :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (h n)

theorem longer {f : Rate} (h : Grows f) (n : Nat) {i j : Nat} (l : i ≤ j) :
    repeatOp f i n ≤ repeatOp f j n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (rises h _))

theorem promotion : Improves promote := by
  intro f h n
  have l := longer h n (show 2 ≤ n+2 by omega)
  exact Nat.lt_of_lt_of_le (rises h (f n)) l

theorem retained {T : Operator} (t : Improves T) {f : Rate} (h : Grows f) (k : Nat) :
    Grows (repeatOp T k f) := by
  induction k with
  | zero => exact h
  | succ k ih => exact fun n => Nat.le_trans (ih n) (Nat.le_of_lt (t _ ih n))

theorem climb {T : Operator} (t : Improves T) {f : Rate} (h : Grows f) (n : Nat)
    {i j : Nat} (l : i ≤ j) : repeatOp T i f n ≤ repeatOp T j f n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (t _ (retained t h _) n))

theorem overtake {T : Operator} (t : Improves T) {f : Rate} (h : Grows f)
    {n k : Nat} (l : k ≤ f n) : repeatOp T k f n < jump T f n :=
  Nat.lt_of_le_of_lt (climb t h n l) (rises (retained t h (f n)) _)

theorem jumpWorks {T : Operator} (t : Improves T) : Improves (jump T) :=
  fun _ h _ => overtake t h (Nat.zero_le _)

theorem everyStage (r : Nat) : Improves (stage r) := by
  induction r with
  | zero => exact promotion
  | succ r ih => exact jumpWorks ih

theorem stageOrder {f : Rate} (h : Grows f) (n : Nat) {i j : Nat} (l : i ≤ j) :
    stage i f n ≤ stage j f n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step l ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (overtake (everyStage _) h
      (show 1 ≤ f n from Nat.lt_of_le_of_lt (Nat.zero_le _) (rises h n))))

/-- Uniform dominance. The crossed thresholds apply to every fixed stage
and every fixed iteration count simultaneously. -/
theorem dominatesLevels {f : Rate} (h : Grows f) (n r k : Nat)
    (a : r ≤ n) (b : k ≤ n) :
    repeatOp (stage r) k f n < diagonal f n :=
  Nat.lt_of_lt_of_le (overtake (everyStage r) h (Nat.le_trans b (Nat.le_of_lt (rises h n))))
    (stageOrder h n (show r+1 ≤ f n by have := rises h n; omega))

theorem growsAgain {f : Rate} (h : Grows f) (n : Nat) : f n < diagonal f n :=
  everyStage (f n) f h n

set_option exponentiation.threshold 600 in
theorem secondWins : entry < secondEntry := growsAgain maskGrowth (2^512)

end
end TreeColors

/- ColorTypes.lean -/
/-!
# A ladder of function types

At level zero the inputs are growth functions. Each new level consists of
functions from the preceding level to itself. The height is a value supplied
by the preceding entry. Application down the ladder composes the entire
diagonal operator a tower-sized number of times.
-/

namespace TreeColors
noncomputable section

/-- The type changes at every step. All of these types live in Type 0. -/
def Level : Nat → Type
  | 0 => Rate
  | k+1 => Level k → Level k

def church (k a : Nat) : Level (k+2) :=
  fun (f : Level k → Level k) => repeatOp f a

def descendTypes (a : Nat) : (k : Nat) → Level (k+2) → Level 2
  | 0,x => x
  | k+1,x => descendTypes a k (x (church k a))

def controller (a : Nat) : Operator → Operator :=
  descendTypes a a (church a a)

/-- The previous score controls both the number of types and the
number of repetitions at each type. -/
def amplify (f : Rate) (n : Nat) := controller (f n) diagonal f n

def thirdEntry := amplify (diagonal mask) (2^512)

/-- An ordinary arithmetic description of the iteration count.
At height zero the tower already has one copy of the base. -/
def stack (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => a^(stack a n)

theorem repeatAdd {α : Type} (f : α → α) (i j : Nat) (x : α) :
    repeatOp f (i+j) x = repeatOp f j (repeatOp f i x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,repeatOp,ih,repeatOp]

theorem repeatMul {α : Type} (f : α → α) (a b : Nat) :
    repeatOp (repeatOp f a) b = repeatOp f (a*b) := by
  funext x
  induction b with
  | zero => rfl
  | succ b ih => rw [repeatOp,ih,Nat.mul_succ,repeatAdd]

theorem applyChurch (k a b : Nat) :
    (church (k+1) b) (church k a) = church k (a^b) := by
  change repeatOp (church k a) b = church k (a^b)
  induction b with
  | zero => rw [Nat.pow_zero];rfl
  | succ b ih =>
    funext f
    change repeatOp ((repeatOp (church k a) b) f) a = repeatOp f (a^(b+1))
    rw [ih,Nat.pow_succ]
    exact repeatMul f (a^b) a

def stackFrom (a b : Nat) : Nat → Nat
  | 0 => b
  | k+1 => stackFrom a (a^b) k

theorem descendCount (a k b : Nat) :
    descendTypes a k (church k b) = church 0 (stackFrom a b k) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [descendTypes,applyChurch,stackFrom]
    exact ih _

theorem stackFromStep (a b k : Nat) :
    stackFrom a b (k+1) = a^(stackFrom a b k) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact ih (a^b)

theorem sameStack (a k : Nat) : stackFrom a a k = stack a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stackFromStep,ih,stack]

theorem controllerCount (a : Nat) (T : Operator) :
    controller a T = repeatOp T (stack a a) := by
  unfold controller
  rw [descendCount,sameStack]
  rfl

theorem stackBase {a : Nat} (h : 0 < a) (k : Nat) : a ≤ stack a k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [stack]
    exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one a).symm)
      (Nat.pow_le_pow_right h (show 1 ≤ stack a k from Nat.lt_of_lt_of_le h ih))

theorem diagonalImproves : Improves diagonal := fun _ h n => growsAgain h n

theorem amplifyCount (f : Rate) (n : Nat) :
    amplify f n = repeatOp diagonal (stack (f n) (f n)) f n := by
  rw [amplify,controllerCount]

/-- A single uniform inequality covers all counts below the tower. -/
theorem beyondRepeats {f : Rate} (h : Grows f) {n k : Nat}
    (l : k < stack (f n) (f n)) :
    repeatOp diagonal k f n < amplify f n := by
  rw [amplifyCount]
  have step : repeatOp diagonal k f n < repeatOp diagonal (k+1) f n :=
    growsAgain (retained diagonalImproves h k) n
  exact Nat.lt_of_lt_of_le step (climb diagonalImproves h n l)

theorem anyFixedCount {f : Rate} (h : Grows f) {n k : Nat} (l : k ≤ n) :
    repeatOp diagonal k f n < amplify f n :=
  beyondRepeats h (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt l (rises h n))
    (stackBase (Nat.lt_of_le_of_lt (Nat.zero_le _) (rises h n)) _))

theorem amplifyImproves : Improves amplify :=
  fun _ h n => anyFixedCount h (Nat.zero_le n)

theorem secondGrowth : Grows (diagonal mask) :=
  fun n => Nat.le_trans (maskGrowth n) (Nat.le_of_lt (growsAgain maskGrowth n))

set_option exponentiation.threshold 600 in
theorem thirdWins : secondEntry < thirdEntry :=
  amplifyImproves _ secondGrowth (2^512)

theorem thirdCountAt (n : Nat) :
    let m := diagonal mask n
    amplify (diagonal mask) n = repeatOp diagonal (stack m m) (diagonal mask) n :=
  amplifyCount (diagonal mask) n

set_option exponentiation.threshold 600 in
theorem thirdCount :
    thirdEntry = repeatOp diagonal (stack secondEntry secondEntry) (diagonal mask) (2^512) :=
  thirdCountAt (2^512)

end
end TreeColors

/- ColorScale.lean -/
/- The comparison scale is defined only here. Neither entry imports it. -/
namespace TreeColors
noncomputable section

/-- Zero arrows is multiplication. One is exponentiation, two give
power towers, and the next operation repeats the preceding one. -/
def arrows (a : Nat) : Nat → Rate
  | 0 => fun x => a*x
  | r+1 => fun x => repeatOp (arrows a r) x 1

theorem squareBound (n : Nat) (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction h with
  | refl => decide
  | @step n l ih =>
    have w : 4*n ≤ n*n := Nat.mul_le_mul_right n l
    rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
    change 4 ≤ n at l
    omega

theorem compareRepeats {p q : Rate} {a : Nat} (h : Grows q)
    (dom : ∀ x y, x ≤ y → a ≤ y → p x ≤ q y)
    {v w : Nat} (vw : v ≤ w) (ay : a ≤ w) (k : Nat) :
    repeatOp p k v ≤ repeatOp q k w := by
  induction k with
  | zero => exact vw
  | succ k ih =>
    have yw : w ≤ repeatOp q k w := longer h w (Nat.zero_le _)
    exact dom _ _ ih (Nat.le_trans ay yw)

theorem scaleBound {f : Rate} (h : Grows f) {a : Nat} (ha : 4 ≤ a) (r : Nat) :
    ∀ x y, x ≤ y → a ≤ y → arrows a r x ≤ repeatOp promote r f y := by
  induction r with
  | zero =>
    intro x y l w
    exact Nat.le_trans (Nat.mul_le_mul w l)
      (Nat.le_trans (squareBound y (Nat.le_trans ha w)) (h y))
  | succ r ih =>
    intro x y l w
    have g := retained promotion h r
    have h1 := compareRepeats g ih (show 1 ≤ y by omega) w x
    exact Nat.le_trans h1 (longer g y (show x ≤ y+2 by omega))

/-- Use just the first two jumps to certify a lower bound. -/
theorem diagonalScale {f : Rate} (h : Grows f) (n : Nat) (a : 4 ≤ f n) :
    arrows (f n) (f n) (f n) < diagonal f n := by
  let g := repeatOp promote (f n) f
  have n1 : f n < g n :=
    Nat.lt_of_lt_of_le (promotion f h n) (climb promotion h n (show 1 ≤ f n by omega))
  have s1 : arrows (f n) (f n) (f n) ≤ stage 1 f n :=
    scaleBound h a (f n) (f n) (g n) (Nat.le_of_lt n1) (Nat.le_of_lt n1)
  have s2 : stage 1 f n < stage 2 f n :=
    overtake (everyStage 1) h (show 1 ≤ f n by omega)
  exact Nat.lt_of_le_of_lt s1 (Nat.lt_of_lt_of_le s2
    (stageOrder h n (show 2 ≤ f n by omega)))

theorem atSize (n : Nat) (l : 4 ≤ n) :
    arrows (mask n) (mask n) (mask n) < diagonal mask n :=
  diagonalScale maskGrowth n (Nat.le_trans l (Nat.le_of_lt (rises maskGrowth n)))

set_option exponentiation.threshold 600 in
theorem arrowComparison : arrows entry entry entry < secondEntry :=
  atSize (2^512) (by decide +kernel)

def tower (height : Nat) := repeatOp (fun x => 2^x) height 1

theorem towerScale {f : Rate} (h : Grows f) (n : Nat) (a : 4 ≤ f n) :
    tower (f n) < diagonal f n := by
  let g := repeatOp promote (f n) f
  have n1 : f n < g n :=
    Nat.lt_of_lt_of_le (promotion f h n) (climb promotion h n (show 1 ≤ f n by omega))
  have p : 1 ≤ g n := Nat.le_trans (show 1 ≤ f n by omega) (Nat.le_of_lt n1)
  have h0 : tower (f n) ≤ repeatOp f (f n) (g n) :=
    compareRepeats (a:=0) h (fun x y l _ => Nat.le_trans
      (Nat.pow_le_pow_right (by decide) l) (h y)) p (Nat.zero_le _) _
  have h1 : tower (f n) ≤ promote f (g n) :=
    Nat.le_trans h0 (longer h (g n) (show f n ≤ g n+2 by omega))
  have h2 : tower (f n) ≤ stage 1 f n :=
    Nat.le_trans h1 (climb promotion h (g n) (show 1 ≤ f n by omega))
  have h3 : stage 1 f n < stage 2 f n :=
    overtake (everyStage 1) h (show 1 ≤ f n by omega)
  exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le h3
    (stageOrder h n (show 2 ≤ f n by omega)))

theorem towerAtSize (n : Nat) (l : 4 ≤ n) :
    tower (mask n) < diagonal mask n :=
  towerScale maskGrowth n (Nat.le_trans l (Nat.le_of_lt (rises maskGrowth n)))

set_option exponentiation.threshold 600 in
theorem towerComparison : tower entry < secondEntry :=
  towerAtSize (2^512) (by decide +kernel)

example : arrows 2 1 4 = 16 := by decide
example : arrows 2 2 3 = 16 := by decide
example : arrows 2 3 3 = 65536 := by decide +kernel
example : tower 4 = 65536 := by decide

end
end TreeColors

/- ColorThirdScale.lean -/
namespace TreeColors
noncomputable section

theorem amplifyScale {f : Rate} (h : Grows f) (n : Nat) (l : 4 ≤ n) :
    arrows (f n) (f n) (f n) < amplify f n := by
  have low := diagonalScale h n (Nat.le_trans l (Nat.le_of_lt (rises h n)))
  have high : diagonal f n < amplify f n := anyFixedCount h (show 1 ≤ n by omega)
  exact Nat.lt_trans low high

set_option exponentiation.threshold 600 in
theorem thirdScale : arrows secondEntry secondEntry secondEntry < thirdEntry :=
  amplifyScale secondGrowth (2^512) (by decide +kernel)

example : stack 2 2 = 16 := by decide
example : stack 2 3 = 65536 := by decide
example : stack 3 1 = 27 := by decide

end
end TreeColors

#print axioms TreeColors.secondWins
#print axioms TreeColors.dominatesLevels
#print axioms TreeColors.arrowComparison
#print axioms TreeColors.thirdWins
#print axioms TreeColors.thirdCount
#print axioms TreeColors.thirdScale
#print axioms TreeColors.towerComparison
