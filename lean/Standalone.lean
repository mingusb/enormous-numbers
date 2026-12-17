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

/- ColorCompact.lean -/
/-! Uniform bounds for finite searches, and compactness of a tree with
a finite menu at each position. No computability assumption on the menus. -/
namespace TreeColors
open Classical
noncomputable section

def Peak (P : Nat → Prop) (n : Nat) := P n ∧ ∀ m, P m → m ≤ n

/-- The maximum, with zero as fallback when no maximum exists. -/
def peak (P : Nat → Prop) : Nat :=
  if h : ∃ n, Peak P n then choose h else 0

theorem hasPeak {P : Nat → Prop} {b : Nat} (f : ∀ n, P n → n ≤ b)
    (e : ∃ n, P n) : Peak P (peak P) := by
  have h : ∃ n, Peak P n := by
    induction b with
    | zero =>
      obtain ⟨n,q⟩ := e
      exact ⟨n,q,fun m p => Nat.le_trans (f m p) (Nat.zero_le n)⟩
    | succ b ih =>
      by_cases q : P (b+1)
      · exact ⟨_,q,f⟩
      apply ih
      intro n p
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (f n p) (fun u => q (Eq.mp (congrArg P u) p)))
  unfold peak
  rw [dite_eq_left h]
  exact choose_spec h

theorem selectOften {A : Type} (l : List A) (P : A → Nat → Prop)
    (h : ∀ k, ∃ a ∈ l, ∃ n ≥ k, P a n) :
    ∃ a ∈ l, ∀ k, ∃ n ≥ k, P a n := by
  induction l with
  | nil => obtain ⟨_,m,_⟩ := h 0; cases m
  | cons a l ih =>
    by_cases ha : ∀ k, ∃ n ≥ k, P a n
    · exact ⟨a,List.mem_cons_self,ha⟩
    obtain ⟨k,hk⟩ := Classical.not_forall.mp ha
    have rem (j : Nat) : ∃ x ∈ l, ∃ n ≥ j, P x n := by
      obtain ⟨x,hx,n,hn,p⟩ := h (k+j)
      refine ⟨x,?_,n,by omega,p⟩
      apply (List.mem_cons.mp hx).resolve_left
      rintro rfl
      exact hk ⟨n,by omega,p⟩
    obtain ⟨x,hx,p⟩ := ih rem
    exact ⟨x,List.mem_cons_of_mem _ hx,p⟩

def Agree {A : Type} (k : Nat) (x y : Nat → A) := ∀ i, i < k → x i = y i

/-- A legal prefix is determined by its first k terms. -/
structure Menus {A : Type} (P : Nat → (Nat → A) → Prop) : Prop where
  cut : ∀ {k m x y}, k ≤ m → Agree k x y → P m x → P k y
  menu : ∀ i, ∃ xs : List A, ∀ {m x}, i < m → P m x → x i ∈ xs

def Viable {A : Type} (P : Nat → (Nat → A) → Prop) (k : Nat) (x : Nat → A) :=
  ∀ j, ∃ m ≥ j, ∃ y, P m y ∧ Agree k y x

theorem extendViable {A : Type} {P : Nat → (Nat → A) → Prop} (r : Menus P)
    {k : Nat} (x : Subtype (Viable P k)) :
    ∃ y : Subtype (Viable P (k+1)), Agree k y.val x.val := by
  obtain ⟨xs,hxs⟩ := r.menu k
  let ok := fun a m => ∃ y, P m y ∧ Agree k y x.val ∧ y k = a
  have many (j : Nat) : ∃ a ∈ xs, ∃ m ≥ j, ok a m := by
    obtain ⟨m,hm,y,p,e⟩ := x.property (j+k+1)
    exact ⟨_,hxs (by omega : k < m) p,m,by omega,y,p,e,rfl⟩
  obtain ⟨a,_,ha⟩ := selectOften xs ok many
  let z := fun i => if i = k then a else x.val i
  have old : Agree k z x.val := fun i hi => ite_eq_right (Nat.ne_of_lt hi)
  refine ⟨⟨z,?_⟩,old⟩
  intro j
  obtain ⟨m,hm,y,p,e,w⟩ := ha j
  refine ⟨m,hm,y,p,?_⟩
  intro i hi
  by_cases h : i = k
  · subst i; exact w.trans (ite_eq_left rfl).symm
  exact (e i (by omega)).trans (old i (by omega)).symm

/-- Arbitrarily long legal prefixes yield a single infinite play. -/
theorem compactPlay {A : Type} {P : Nat → (Nat → A) → Prop} (r : Menus P)
    (h : ∀ j, ∃ m ≥ j, ∃ y, P m y) : ∃ f, ∀ k, P k f := by
  obtain ⟨_,_,x,_⟩ := h 0
  have v : Viable P 0 x := by
    intro j
    obtain ⟨m,hm,y,p⟩ := h j
    exact ⟨m,hm,y,p,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  let z : (i : Nat) → Subtype (Viable P i) :=
    Nat.rec ⟨x,v⟩ (fun _ t => choose (extendViable r t))
  have step (i : Nat) : Agree i (z (i+1)).val (z i).val :=
    choose_spec (extendViable r (z i))
  let f := fun i => (z (i+1)).val i
  have keep (i k : Nat) (e : i < k) : (z k).val i = f i := by
    change i+1 ≤ k at e
    induction e with
    | refl => rfl
    | step l ih => exact (step _ i l).trans ih
  refine ⟨f,fun k => ?_⟩
  obtain ⟨m,hm,y,p,e⟩ := (z k).property k
  exact r.cut hm (fun i hi => (e i hi).trans (keep i k hi)) p

theorem finitePlay {A : Type} {P : Nat → (Nat → A) → Prop} (r : Menus P)
    (z : ∃ x, P 0 x) (h : ∀ f, (∀ k, P k f) → False) :
    Peak (fun k => ∃ f, P k f) (peak fun k => ∃ f, P k f) := by
  have d : ¬∀ j, ∃ m ≥ j, ∃ y, P m y := by
    intro u
    obtain ⟨f,p⟩ := compactPlay r u
    exact h f p
  obtain ⟨j,hj⟩ := Classical.not_forall.mp d
  exact hasPeak (b := j) (fun m p => Nat.le_of_not_ge (fun ge => hj ⟨m,ge,p⟩)) ⟨0,z⟩

/-- A relation has no infinite bad sequence. -/
def Inevitable {A : Type} (R : A → A → Prop) :=
  ∀ x : Nat → A, ∃ i j, i < j ∧ R (x i) (x j)

/-- The objects are small at their time of appearance. No earlier
object can be embedded into any later one. -/
def Avoid {A : Type} (R : A → A → Prop) (S : Nat → A → Prop)
    (k : Nat) (x : Nat → A) :=
  (∀ i, i < k → S i (x i)) ∧ ∀ i j, i < j → j < k → ¬ R (x i) (x j)

def record {A : Type} (R : A → A → Prop) (S : Nat → A → Prop) :=
  peak (fun k => ∃ x, Avoid R S k x)

def Limited {A : Type} (S : Nat → A → Prop) :=
  ∀ i, ∃ xs : List A, ∀ a, S i a → a ∈ xs

theorem recordExact {A : Type} [Inhabited A] {R : A → A → Prop} {S : Nat → A → Prop}
    (r : Inevitable R) (s : Limited S) :
    Peak (fun k => ∃ x, Avoid R S k x) (record R S) := by
  refine finitePlay ⟨?_,?_⟩ ⟨default,fun _ h => by omega,fun _ _ _ h => by omega⟩ ?_
  · intro k m x y le e p
    constructor
    · intro i l
      rw [← e i l]
      exact p.1 i (by omega)
    intro i j a b
    rw [← e i (by omega),← e j b]
    exact p.2 i j a (by omega)
  · intro i
    obtain ⟨xs,h⟩ := s i
    exact ⟨xs,fun l p => h _ (p.1 i l)⟩
  intro f h
  obtain ⟨i,j,a,b⟩ := r f
  exact (h (j+1)).2 i j a (Nat.lt_succ_self _) b

theorem naturalsLeast (P : Nat → Prop) (h : ∃ j, P j) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨j,p⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases q : ∃ k, k < j ∧ P k
    · obtain ⟨k,l,u⟩ := q
      exact ih k l u
    exact ⟨j,p,fun k u => Nat.le_of_not_lt (fun l => q ⟨k,l,u⟩)⟩

def Increases (f : Rate) := ∀ ⦃i j⦄, i < j → f i < f j

theorem increasesOfStep {f : Rate} (h : ∀ i, f i < f (i+1)) : Increases f := by
  intro i j l
  induction l with
  | refl => exact h i
  | step _ ih => exact Nat.lt_trans ih (h _)

/-- Successively visit a minimum of the remaining tail. -/
theorem risingPart (a : Rate) :
    ∃ f, Increases f ∧ ∀ ⦃i j⦄, i < j → a (f i) ≤ a (f j) := by
  have step (k : Nat) : ∃ i, k ≤ i ∧ ∀ j, k ≤ j → a i ≤ a j := by
    obtain ⟨_,⟨i,h,rfl⟩,l⟩ := naturalsLeast (fun n => ∃ i, k ≤ i ∧ a i = n)
      ⟨_,k,Nat.le_refl _,rfl⟩
    exact ⟨i,h,fun j p => l _ ⟨j,p,rfl⟩⟩
  let m := fun k => choose (step k)
  let f : Rate := Nat.rec (m 0) (fun _ prev => m (prev+1))
  have inc : Increases f :=
    increasesOfStep (fun k => (choose_spec (step (f k+1))).1)
  refine ⟨f,inc,?_⟩
  intro i j l
  cases i with
  | zero => exact (choose_spec (step 0)).2 _ (Nat.zero_le _)
  | succ i => exact (choose_spec (step (f i+1))).2 _ (inc (by omega))

end
end TreeColors

/- ColorVectors.lean -/
/-! Controlled Dickson sequences. At move i the largest permitted
coordinate is n + i. An earlier vector may never fit in a later vector. -/
namespace TreeColors
noncomputable section
namespace Vectors

abbrev Vec (d : Nat) := Fin d → Nat
def Fits {d} (a b : Vec d) := ∀ i, a i ≤ b i
def Box {d} (n : Nat) (a : Vec d) := ∀ i, a i ≤ n

def run (d n : Nat) := record (@Fits d) (fun t => Box (n+t))

end Vectors

/-- The length of the longest legal play in a square box, initially
allowing one unit of coordinate value per dimension. -/
def fourthEntry := Vectors.run thirdEntry thirdEntry

namespace Vectors

def consV {d} (a : Nat) (v : Vec d) : Vec (d+1) := Fin.cases a v

theorem boxes (d n : Nat) : ∃ l : List (Vec d), ∀ v, Box n v → v ∈ l := by
  induction d with
  | zero =>
    refine ⟨[default],fun v _ => ?_⟩
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ d ih =>
    obtain ⟨xs,h⟩ := ih
    refine ⟨(List.range (n+1)).flatMap (fun i => xs.map (consV i)),fun v b => ?_⟩
    let w := fun i : Fin d => v i.succ
    have e : consV (v 0) w = v := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    exact List.mem_flatMap.mpr ⟨v 0,List.mem_range.mpr (Nat.lt_succ_of_le (b 0)),
      List.mem_map.mpr ⟨w,h w (fun i => b i.succ),e⟩⟩

theorem dickson (d : Nat) : Inevitable (@Fits d) := by
  induction d with
  | zero => exact fun _ => ⟨0,1,by decide,fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro x
    obtain ⟨f,h,g⟩ := risingPart (fun i => x i 0)
    obtain ⟨i,j,l,e⟩ := ih (fun k a => x (f k) a.succ)
    refine ⟨f i,f j,h l,?_⟩
    intro a
    induction a using Fin.cases with
    | zero => exact g l
    | succ a => exact e a

theorem exactRun (d n : Nat) :
    Peak (fun k => ∃ x, Avoid (@Fits d) (fun i => Box (n+i)) k x) (run d n) :=
  recordExact (dickson d) (fun i => boxes d (n+i))

/-- A bad sequence indexed by its current budget, from n through m−1. -/
def Path (d n m : Nat) :=
  ∃ x : Nat → Vec d, (∀ t, n ≤ t → t < m → Box t (x t)) ∧
    ∀ s t, n ≤ s → s < t → t < m → ¬Fits (x s) (x t)

theorem pathLength {d n m} (p : Path d n m) : m - n ≤ run d n := by
  obtain ⟨x,b,h⟩ := p
  apply (exactRun d n).2
  exact ⟨fun i => x (n+i),fun i l => b (n+i) (by omega) (by omega),
    fun i j a c => h (n+i) (n+j) (by omega) (by omega) (by omega)⟩

/-- The endpoint of the strategy, expressed in units of the current budget. -/
def finish : Nat → Rate
  | 0 => fun n => n+1
  | d+1 => fun n => repeatOp (finish d) (n+1) n

theorem iterGE {f : Rate} (h : ∀ n, n < f n) (i n : Nat) :
    n + i ≤ repeatOp f i n := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (h _)

theorem further (d n : Nat) : n < finish d n := by
  induction d generalizing n with
  | zero => exact Nat.lt_succ_self _
  | succ d ih =>
    rw [finish]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right n n)
      (iterGE ih n n)) (ih _)

theorem turn {A : Type} (f : A → A) (i : Nat) (n : A) :
    repeatOp f (i+1) n = repeatOp f i (f n) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg f ih

/-- A new coordinate separates successive blocks. Inside a block
we spend the entire available budget in the other coordinates. -/
theorem blocks {d : Nat} (paths : ∀ n, Path d n (finish d n))
    (k n : Nat) (l : k ≤ n+1) :
    let m := repeatOp (finish d) k n
    ∃ x : Nat → Vec (d+1), (∀ t, n ≤ t → t < m → Box t (x t) ∧ x t 0 < k) ∧
      ∀ s t, n ≤ s → s < t → t < m → ¬Fits (x s) (x t) := by
  induction k generalizing n with
  | zero =>
    simp only [repeatOp]
    exact ⟨default,fun _ _ _ => by omega,fun _ _ _ _ _ => by omega⟩
  | succ k ih =>
    rw [turn]
    let m := finish d n
    have r : n < m := further d n
    obtain ⟨x,b,h⟩ := paths n
    obtain ⟨y,c,g⟩ := ih m (by omega)
    let z := fun i => if i < m then consV k (x i) else y i
    refine ⟨z,?_,?_⟩
    · intro t a e
      unfold z
      by_cases w : t < m
      · rw [ite_eq_left w]
        refine ⟨?_,Nat.lt_succ_self k⟩
        intro i
        induction i using Fin.cases with
        | zero => exact (show k ≤ t by omega)
        | succ i => exact b t a w i
      rw [ite_eq_right w]
      have v := c t (by omega) e
      exact ⟨v.1,Nat.lt_succ_of_lt v.2⟩
    intro s t a e u
    unfold z
    by_cases v : t < m
    · rw [ite_eq_left v,ite_eq_left (show s < m by omega)]
      exact fun p => h s t a e v (fun j => p j.succ)
    rw [ite_eq_right v]
    by_cases w : s < m
    · rw [ite_eq_left w]
      exact fun p => Nat.not_le_of_lt (c t (by omega) u).2 (p 0)
    rw [ite_eq_right w]
    exact g s t (by omega) e u

theorem strategy (d n : Nat) : Path d n (finish d n) := by
  induction d generalizing n with
  | zero =>
    change Path 0 n (n+1)
    exact ⟨default,fun _ _ _ i => Fin.elim0 i,fun _ _ _ _ _ => by omega⟩
  | succ d ih =>
    obtain ⟨x,b,h⟩ := blocks ih (n+1) n (Nat.le_refl _)
    rw [finish]
    exact ⟨x,fun t a e => (b t a e).1,h⟩

theorem lower (d n : Nat) : finish d n - n ≤ run d n :=
  pathLength (strategy d n)

theorem double (d n : Nat) : n+n+1 ≤ finish (d+1) n := by
  rw [finish]
  exact iterGE (further d) (n+1) n

theorem rectangular (d n : Nat) : n < run (d+1) n := by
  have a := double d n
  have b := lower (d+1) n
  omega

theorem square (n : Nat) (h : 0 < n) : n < run n n := by
  cases n with
  | zero => omega
  | succ k => exact rectangular _ _

theorem grows (d : Nat) : Grows (finish (d+2)) := by
  intro n
  have aux (i : Nat) : 2^i ≤ repeatOp (finish (d+1)) (i+1) n := by
    induction i with
    | zero => exact Nat.le_trans (Nat.le_add_left 1 n) (iterGE (further _) 1 n)
    | succ i ih =>
      rw [Nat.pow_succ,repeatOp]
      have l := double d (repeatOp (finish (d+1)) (i+1) n)
      omega
  rw [finish]
  exact aux n

end Vectors

set_option exponentiation.threshold 600 in
theorem thirdLarge : 4 ≤ thirdEntry :=
  Nat.le_trans (by decide +kernel : 4 ≤ 2^512)
    (Nat.le_trans (Nat.le_of_lt (rises secondGrowth _)) (Nat.le_of_lt thirdWins))

theorem fourthWins : thirdEntry < fourthEntry :=
  Vectors.square _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) thirdLarge)

end
end TreeColors

/- ColorVectorScale.lean -/
/- The count of rounds in the vector game beats an arrow expression
involving almost as many arrows as there are coordinates. -/
namespace TreeColors
noncomputable section
namespace Vectors

theorem scale {a : Nat} (ha : 4 ≤ a) (r s : Nat) :
    ∀ x y, x ≤ y → a ≤ y → arrows a r x ≤ finish (s+r+2) y := by
  induction r with
  | zero =>
    intro x y l w
    exact Nat.le_trans (Nat.mul_le_mul w l)
      (Nat.le_trans (squareBound y (Nat.le_trans ha w)) (grows s y))
  | succ r ih =>
    intro x y l w
    have g := grows (s+r)
    have p := compareRepeats g ih (show 1 ≤ y by omega) w x
    rw [arrows,finish]
    exact Nat.le_trans p (longer g y (show x ≤ y+1 by omega))

theorem surplus (r s n : Nat) (h : 4 ≤ n) :
    arrows n (r+1) n < run (s+r+3) n := by
  let t := repeatOp (finish (s+r+2)) n n
  have g := grows (s+r)
  have a : arrows n (r+1) n ≤ t :=
    compareRepeats g (scale h r s) (by omega : 1 ≤ n) (Nat.le_refl n) n
  have b : n ≤ t := longer g n (Nat.zero_le n)
  have c : t+t+1 ≤ finish (s+r+3) n := by
    rw [finish]
    exact double (s+r+1) t
  have e := lower (s+r+3) n
  omega

theorem above (n : Nat) (h : 4 ≤ n) : arrows n (n-2) n < run n n := by
  have e := surplus (n-3) 0 n h
  rw [show 0+(n-3)+3 = n by omega,show n-3+1 = n-2 by omega] at e
  exact e

end Vectors

theorem fourthScale :
    arrows thirdEntry (thirdEntry-2) thirdEntry < fourthEntry :=
  Vectors.above _ thirdLarge

end
end TreeColors

/- ColorMinimal.lean -/
/-! Infinite increasing subsequences, minimal bad sequences, and their
proper subobjects. These lemmas also work for non-transitive relations. -/
namespace TreeColors
open Classical
noncomputable section

def Bad {A : Type} (R : A → A → Prop) (x : Nat → A) :=
  ∀ i j, i < j → ¬R (x i) (x j)

theorem inevitableOf {A : Type} {R : A → A → Prop}
    (h : ∀ x, Bad R x → False) : Inevitable R := by
  intro x
  apply Classical.byContradiction
  exact fun no => h x (fun i j a b => no ⟨i,j,a,b⟩)

def CofinalSet (S : Nat → Prop) := ∀ k, ∃ i ≥ k, S i

def after (R : Nat → Nat → Prop) (S : Nat → Prop) (i j : Nat) :=
  S j ∧ i < j ∧ R i j

theorem pivot {R : Nat → Nat → Prop} (h : Inevitable R)
    {S : Nat → Prop} (s : CofinalSet S) :
    ∃ i, S i ∧ CofinalSet (after R S i) := by
  apply Classical.byContradiction
  intro no
  have step (i : Subtype S) : ∃ j : Subtype S, i.val < j.val ∧
      ∀ k : Subtype S, j.val ≤ k.val → ¬R i.val k.val := by
    have d : ¬CofinalSet (after R S i.val) := fun v => no ⟨_,i.property,v⟩
    obtain ⟨u,p⟩ := Classical.not_forall.mp d
    obtain ⟨j,l,b⟩ := s (u+i.val+1)
    exact ⟨⟨j,b⟩,show i.val < j by omega,
      fun k r e => p ⟨k.val,by change j ≤ k.val at r; omega,k.property,
        by change j ≤ k.val at r; omega,e⟩⟩
  obtain ⟨t,_,v⟩ := s 0
  let f : Nat → Subtype S := Nat.rec ⟨t,v⟩ (fun _ i => choose (step i))
  have inc : Increases (fun i => (f i).val) :=
    increasesOfStep (fun i => (choose_spec (step (f i))).1)
  obtain ⟨i,j,w,p⟩ := h (fun i => (f i).val)
  have w' : (f (i+1)).val ≤ (f j).val := by
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ j by omega) with e|e
    · rw [e]; exact Nat.le_refl _
    exact Nat.le_of_lt (inc e)
  exact (choose_spec (step (f i))).2 (f j) w' p

theorem goodPart {A : Type} {R : A → A → Prop} (h : Inevitable R)
    (x : Nat → A) : ∃ f, Increases f ∧ ∀ ⦃i j⦄, i < j → R (x (f i)) (x (f j)) := by
  let Q := fun i j => R (x i) (x j)
  have hh : Inevitable Q := fun g => h (fun i => x (g i))
  let sel := fun t : Subtype CofinalSet => choose (pivot hh t.property)
  let next := fun t : Subtype CofinalSet =>
    (⟨after Q t.val (sel t),(choose_spec (pivot hh t.property)).2⟩ : Subtype CofinalSet)
  let z : Nat → Subtype CofinalSet :=
    Nat.rec ⟨fun _ => True,fun k => ⟨k,Nat.le_refl _,trivial⟩⟩ (fun _ s => next s)
  let f := fun i => sel (z i)
  have down (j k a : Nat) (l : k ≤ j) : (z j).val a → (z k).val a := by
    induction l with
    | refl => exact id
    | step _ ih => exact fun p => ih p.1
  have stay (j k : Nat) (l : k ≤ j) : after Q (z k).val (f k) (f (j+1)) :=
    down (j+1) (k+1) _ (Nat.succ_le_succ l) (choose_spec (pivot hh (z (j+1)).property)).1
  have later (i j) (l : i < j) : after Q (z i).val (f i) (f j) := by
    cases j with
    | zero => omega
    | succ j => exact stay j i (by omega)
  exact ⟨f,fun i j l => (later i j l).2.1,fun i j l => (later i j l).2.2⟩

def MinimalBad {A : Type} (R : A → A → Prop) (size : A → Nat) (x : Nat → A) :=
  Bad R x ∧ ∀ k y, Bad R y → Agree k y x → size (x k) ≤ size (y k)

theorem shortestBad {A : Type} {R : A → A → Prop} (size : A → Nat) {x}
    (b : Bad R x) : ∃ y, MinimalBad R size y := by
  let B := {y // Bad R y}
  have step (k : Nat) (t : B) : ∃ u : B, Agree k u.val t.val ∧
      ∀ v : B, Agree k v.val t.val → size (u.val k) ≤ size (v.val k) := by
    let P := fun m => ∃ u : B, Agree k u.val t.val ∧ size (u.val k) = m
    obtain ⟨_,⟨u,h,rfl⟩,s⟩ := naturalsLeast P ⟨_,t,fun _ _ => rfl,rfl⟩
    exact ⟨u,h,fun v e => s _ ⟨v,e,rfl⟩⟩
  let z : Nat → B := Nat.rec ⟨x,b⟩ (fun k t => choose (step k t))
  let f := fun i => (z (i+1)).val i
  have e (i k : Nat) (l : i < k) : (z k).val i = f i := by
    change i+1 ≤ k at l
    induction l with
    | refl => rfl
    | @step k l ih => exact ((choose_spec (step k (z k))).1 i l).trans ih
  refine ⟨f,?_,?_⟩
  · intro i j l p
    rw [← e i (j+1) (by omega),← e j (j+1) (by omega)] at p
    exact (z (j+1)).property i j l p
  intro k y h a
  exact (choose_spec (step k (z k))).2 ⟨y,h⟩ (fun i l => (a i l).trans (e i k l).symm)

theorem inevitableMinimal {A : Type} {R : A → A → Prop} (size : A → Nat)
    (p : ∀ x, MinimalBad R size x → False) : Inevitable R := by
  apply inevitableOf
  intro x h
  obtain ⟨y,m⟩ := shortestBad size h
  exact p y m

def Under {A : Type} (sub : A → A → Prop) (x : Nat → A) :=
  {a // ∃ i, sub a (x i)}

/-- The collection of all proper children in a minimal bad sequence
cannot itself admit a bad sequence. Splice such a sequence into the
original one at the first parent, contradicting minimality there. -/
theorem childrenGood {A : Type} {R sub : A → A → Prop} {size : A → Nat} {x}
    (b : MinimalBad R size x)
    (shrinks : ∀ {a c}, sub a c → size a < size c)
    (liftR : ∀ {a c d}, R a c → sub c d → R a d) :
    Inevitable (fun a c : Under sub x => R a.val c.val) := by
  apply inevitableOf
  intro y bad
  let p := fun i => choose (y i).property
  have child (i : Nat) : sub (y i).val (x (p i)) := choose_spec (y i).property
  obtain ⟨f,inc,mono⟩ := risingPart p
  let k := p (f 0)
  let z := fun i => if i < k then x i else (y (f (i-k))).val
  have old : Agree k z x := fun _ l => ite_eq_left l
  have ab : Bad R z := by
    intro i j l e
    by_cases hj : j < k
    · rw [old i (by omega),old j hj] at e
      exact b.1 i j l e
    have right : z j = (y (f (j-k))).val := ite_eq_right hj
    rw [right] at e
    by_cases hi : i < k
    · rw [old i hi] at e
      have u : k ≤ p (f (j-k)) := by
        rcases Nat.eq_zero_or_pos (j-k) with eq|pos
        · rw [eq]; exact Nat.le_refl _
        exact mono pos
      exact b.1 i _ (Nat.lt_of_lt_of_le hi u) (liftR e (child _))
    have left : z i = (y (f (i-k))).val := ite_eq_right hi
    rw [left] at e
    exact bad _ _ (inc (show i-k < j-k by omega)) e
  have low := b.2 k z ab old
  have eq : z k = (y (f 0)).val := by simp [z]
  rw [eq] at low
  exact Nat.not_le_of_lt (shrinks (child _)) low

end
end TreeColors

/- ColorHigman.lean -/
/-! Higman's lemma over any relation that forces an increasing pair. -/
namespace TreeColors
open Classical
noncomputable section

inductive Embeds {A : Type} (R : A → A → Prop) : List A → List A → Prop
  | nil : Embeds R [] []
  | drop {a u v} : Embeds R u v → Embeds R u (a::v)
  | keep {a b u v} : R a b → Embeds R u v → Embeds R (a::u) (b::v)

namespace Embeds
variable {A : Type} {R : A → A → Prop}

theorem empty (w : List A) : Embeds R [] w := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .drop ih

theorem short {u v} (h : Embeds R u v) : u.length ≤ v.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | drop _ ih => exact Nat.le.step ih
  | keep _ _ ih => exact Nat.succ_le_succ ih

def Tail (u v : List A) := ∃ a, v = a :: u

theorem higman (r : Inevitable R) : Inevitable (Embeds R) := by
  apply inevitableMinimal List.length
  intro x b
  have pos (i : Nat) : ∃ a w, x i = a::w := by
    cases e : x i with
    | nil => exact False.elim (b.1 i (i+1) (by omega) (e.symm ▸ empty _))
    | cons a w => exact ⟨a,w,rfl⟩
  have u : Inevitable (fun a c : Under Tail x => Embeds R a.val c.val) := by
    apply childrenGood b
    · rintro _ _ ⟨_,rfl⟩
      exact Nat.lt_succ_self _
    rintro _ _ _ p ⟨_,rfl⟩
    exact .drop p
  let a := fun i => choose (pos i)
  let w := fun i => choose (choose_spec (pos i))
  have e (i) : x i = a i :: w i := choose_spec (choose_spec (pos i))
  obtain ⟨f,inc,ok⟩ := goodPart r a
  obtain ⟨i,j,l,g⟩ := u (fun k => ⟨w (f k),f k,a (f k),e _⟩)
  apply b.1 _ _ (inc l)
  rw [e,e (f j)]
  exact .keep (ok l) g

end Embeds

theorem naturalOrder : Inevitable (fun a b : Nat => a ≤ b) := by
  intro x
  obtain ⟨f,inc,ok⟩ := risingPart x
  exact ⟨_,_,inc (Nat.lt_succ_self 0),ok (Nat.lt_succ_self 0)⟩

/-- All words of length at most k over a finite menu. -/
def words {A : Type} (l : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => [] :: l.flatMap (fun a => (words l k).map (List.cons a))

theorem wordsMem {A : Type} {l v : List A} {k : Nat} (b : v.length ≤ k)
    (h : ∀ i ∈ v, i ∈ l) : v ∈ words l k := by
  induction k generalizing v with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero b)
    simp [words,e]
  | succ k ih =>
    rw [words]
    cases v with
    | nil => exact List.mem_cons_self
    | cons a v =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨a,h _ List.mem_cons_self,List.mem_map.mpr
        ⟨v,ih (Nat.le_of_succ_le_succ b) (fun _ p => h _ (List.mem_cons_of_mem _ p)),rfl⟩⟩

end
end TreeColors

/- ColorWords.lean -/
/-! Words with bounded length and bounded letters, both growing with time. -/
namespace TreeColors
noncomputable section
namespace Words

abbrev Fits := Embeds (fun a b : Nat => a ≤ b)
def Small (k : Nat) (w : List Nat) := w.length ≤ k ∧ ∀ a ∈ w, a ≤ k
def run (n : Nat) := record Fits (fun i => Small (n+i))

end Words

def fifthEntry := Words.run fourthEntry

namespace Words

theorem options (k : Nat) : ∃ l, ∀ w, Small k w → w ∈ (l : List (List Nat)) :=
  ⟨words (List.range (k+1)) k,fun _ b => wordsMem b.1
    (fun i hi => List.mem_range.mpr (Nat.lt_succ_of_le (b.2 i hi)))⟩

theorem exactRun (n : Nat) :
    Peak (fun k => ∃ x, Avoid Fits (fun i => Small (n+i)) k x) (run n) :=
  recordExact (Embeds.higman naturalOrder) (fun i => options (n+i))

theorem equalWidth {d : Nat} (x y : Vectors.Vec d)
    (h : Fits (List.ofFn x) (List.ofFn y)) : Vectors.Fits x y := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ] at h
    cases h with
    | drop p =>
      have bad := p.short
      simp only [List.length_cons,List.length_ofFn] at bad
      omega
    | keep a p =>
      intro i
      induction i using Fin.cases with
      | zero => exact a
      | succ i => exact ih _ _ p i

/-- Use optimal vector plays in successively smaller dimensions.
The budget of a block includes every turn spent on wider words. -/
def cascade : Nat → Rate
  | 0 => fun _ => 1
  | d+1 => fun n =>
    let k := Vectors.run (d+1) n
    k + cascade d (n+k)

theorem cascadePos (d n : Nat) : 0 < cascade d n := by
  cases d with
  | zero => exact Nat.lt_succ_self _
  | succ d =>
    rw [cascade]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le n) (Vectors.rectangular d n))
      (Nat.le_add_right ..)

theorem play (d n : Nat) (v : d ≤ n) :
    ∃ z, Avoid Fits (fun i => Small (n+i)) (cascade d n) z ∧
      ∀ i, i < cascade d n → (z i).length ≤ d := by
  induction d generalizing n with
  | zero =>
    rw [cascade]
    exact ⟨fun _ => [],⟨fun _ _ => ⟨Nat.zero_le _,by simp⟩,
      fun i j l u => by change j < 1 at u;omega⟩,fun _ _ => Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨x,b,h⟩ := (Vectors.exactRun (d+1) n).1
    let k := Vectors.run (d+1) n
    obtain ⟨y,⟨c,g⟩,e⟩ := ih (n+k) (by omega)
    let z := fun i => if i < k then List.ofFn (x i) else y (i-k)
    have left (i : Nat) (l : i < k) : z i = List.ofFn (x i) := ite_eq_left l
    have right (i : Nat) (l : k ≤ i) : z i = y (i-k) := ite_eq_right (Nat.not_lt_of_le l)
    rw [cascade]
    change ∃ z, Avoid Fits (fun i => Small (n+i)) (k + cascade d (n+k)) z ∧
      ∀ i, i < k + cascade d (n+k) → (z i).length ≤ d+1
    refine ⟨z,⟨?_,?_⟩,?_⟩
    · intro i l
      by_cases w : i < k
      · rw [left _ w]
        refine ⟨by rw [List.length_ofFn]; omega,?_⟩
        intro a ha
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
        exact b i w j
      rw [right i (by omega),show n+i = n+k+(i-k) by omega]
      exact c _ (by omega)
    · intro i j l u
      by_cases a : j < k
      · rw [left j a,left i (by omega)]
        exact fun p => h i j l a (equalWidth _ _ p)
      rw [right j (by omega)]
      by_cases o : i < k
      · rw [left i o]
        intro p
        have low := p.short
        rw [List.length_ofFn] at low
        have high := e (j-k) (by omega)
        omega
      rw [right i (by omega)]
      exact g _ _ (by omega) (by omega)
    intro i l
    by_cases o : i < k
    · rw [left _ o,List.length_ofFn]
      exact Nat.le_refl _
    rw [right i (by omega)]
    exact Nat.le.step (e _ (by omega))

theorem cascadeBound {d n} (v : d ≤ n) : cascade d n ≤ run n := by
  obtain ⟨z,p,_⟩ := play d n v
  exact (exactRun n).2 _ ⟨z,p⟩

theorem extendsVector {d n : Nat} (u : 0 < d) (v : d ≤ n) :
    Vectors.run d n < run n := by
  cases d with
  | zero => omega
  | succ d =>
    apply Nat.lt_of_lt_of_le _ (cascadeBound v)
    exact Nat.lt_add_of_pos_right (cascadePos d _)

end Words

theorem fourthLarge : 4 ≤ fourthEntry :=
  Nat.le_trans thirdLarge (Nat.le_of_lt fourthWins)

theorem fifthWins : fourthEntry < fifthEntry :=
  let h := Nat.lt_of_lt_of_le (show 0 < 4 by decide) fourthLarge
  Nat.lt_trans (Vectors.square _ h) (Words.extendsVector h (Nat.le_refl _))

end
end TreeColors

/- ColorBlocks.lean -/
/-! Amplifying a play by embedding entire rounds under decreasing markers. -/
namespace TreeColors
noncomputable section

/-- The last budget after k full games. -/
def bank (f : Rate) : Nat → Rate
  | 0 => fun n => n
  | k+1 => fun n => bank f k (n + f n)

theorem bankBase (f : Rate) (k n : Nat) : n ≤ bank f k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Nat.le_add_right n (f n)) (ih _)

theorem bankMore {f : Rate} {n} (h : ∀ m, n ≤ m → 0 < f m)
    {k : Nat} (l : 0 < k) : n < bank f k n := by
  cases k with
  | zero => omega
  | succ k =>
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (h n (Nat.le_refl _))) (bankBase f k _)

theorem enrich {f : Rate} {n} (h : ∀ m, n ≤ m → 0 < f m)
    {k : Nat} (l : 2 ≤ k) : f n < bank f k n - n := by
  cases k with
  | zero => omega
  | succ k =>
    have e := bankMore (f:=f) (n:=n+f n) (fun m a => h m (by omega)) (k:=k) (by omega)
    rw [bank]
    change f n < bank f k (n+f n) - n
    omega

structure Coding {A B : Type} (R : A → A → Prop) (S : Nat → A → Prop)
    (T : B → B → Prop) (U : Nat → B → Prop) (c : Nat → A → B) (floor : Nat) : Prop where
  fits : ∀ {t j x}, floor ≤ t → 0 < j → j ≤ t → S t x → U t (c j x)
  reflect : ∀ {i j x y}, 0 < i → 0 < j → T (c i x) (c j y) → i ≤ j ∧ R x y

theorem pack {A B : Type} [Inhabited B]
    {R : A → A → Prop} {S : Nat → A → Prop}
    {T : B → B → Prop} {U : Nat → B → Prop}
    {c : Nat → A → B} {a : Nat} {f : Rate}
    (cc : Coding R S T U c a)
    (plays : ∀ n, ∃ x, Avoid R (fun i => S (n+i)) (f n) x)
    (k n : Nat) (lo : a ≤ n) (fit : k ≤ n) :
    ∃ x, Avoid T (fun i => U (n+i)) (bank f k n - n) x ∧
      ∀ i, i < bank f k n - n → ∃ j, 0 < j ∧ j ≤ k ∧ ∃ y, x i = c j y := by
  induction k generalizing n with
  | zero =>
    simp only [bank,Nat.sub_self]
    exact ⟨default,⟨fun _ _ => by omega,fun _ _ _ _ => by omega⟩,fun _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨x,b,h⟩ := plays n
    obtain ⟨y,⟨d,g⟩,e⟩ := ih (n+f n) (by omega) (by omega)
    let z := fun i => if i < f n then c (k+1) (x i) else y (i-f n)
    have left (i : Nat) (l : i < f n) : z i = c (k+1) (x i) := ite_eq_left l
    have right (i : Nat) (l : f n ≤ i) : z i = y (i-f n) := ite_eq_right (Nat.not_lt_of_le l)
    rw [bank]
    dsimp only
    refine ⟨z,⟨?_,?_⟩,?_⟩
    · intro i l
      by_cases w : i < f n
      · rw [left i w]
        exact cc.fits (by omega) (by omega) (by omega) (b i w)
      rw [right i (by omega),show n+i = n+f n+(i-f n) by omega]
      exact d _ (by omega)
    · intro i j l u
      by_cases w : j < f n
      · rw [left i (by omega),left j w]
        exact fun p => h i j l w (cc.reflect (by omega) (by omega) p).2
      rw [right j (by omega)]
      by_cases o : i < f n
      · obtain ⟨r,hr,le,t,eq⟩ := e (j-f n) (by omega)
        rw [left i o,eq]
        exact fun p => Nat.not_le_of_lt (Nat.lt_succ_of_le le) (cc.reflect (by omega) hr p).1
      rw [right i (by omega)]
      exact g _ _ (by omega) (by omega)
    intro i l
    by_cases w : i < f n
    · exact ⟨k+1,by omega,Nat.le_refl _,x i,left i w⟩
    obtain ⟨r,hr,le,t,eq⟩ := e (i-f n) (by omega)
    exact ⟨r,hr,by omega,t,(right i (by omega)).trans eq⟩

end
end TreeColors

/- ColorGarden.lean -/
/-! Finite labelled plane trees. Within a tree one may pass down to a
subtree. At matched roots compare labels and retain children in order. -/
namespace TreeColors
open Classical
noncomputable section
namespace Garden

inductive Plant where
  | root (label : Nat) (children : List Plant)
deriving Inhabited

open Plant

inductive Fits : Plant → Plant → Prop
  | dive {a b u v} : b ∈ v → Fits a b → Fits a (root u v)
  | meet {a b u v} : a ≤ b → Embeds Fits u v → Fits (root a u) (root b v)

def pool (budget : Nat) : Nat → List Plant
  | 0 => []
  | h+1 => (List.range (budget+1)).flatMap (fun a =>
      (words (pool budget h) budget).map (root a))

def Allowed (k : Nat) (x : Plant) := x ∈ pool k k

def run (n : Nat) := record Fits (fun i => Allowed (n+i))

end Garden

def sixthEntry := Garden.run fifthEntry

namespace Garden
open Plant

def Child (s t : Plant) := s ∈ (match t with | root _ v => v)

theorem proper {s t} (h : Child s t) : sizeOf s < sizeOf t := by
  cases t with
  | root b v =>
    change s ∈ v at h
    have l := List.sizeOf_lt_of_mem h
    simp only [Plant.root.sizeOf_spec]
    omega

theorem unpackList {A : Type} {Q : A → A → Prop} (f : A → Plant)
    (liftQ : ∀ a b, Q a b → Fits (f a) (f b)) {l m : List A}
    (e : Embeds Q l m) : Embeds Fits (l.map f) (m.map f) := by
  induction e with
  | nil => exact .nil
  | drop _ ih => exact .drop ih
  | keep p _ ih => exact .keep (liftQ _ _ p) ih

/-- Ordered, labelled version of the tree theorem. -/
theorem kruskal : Inevitable Fits := by
  apply inevitableMinimal sizeOf
  intro x b
  let A := {s // ∃ i, Child s (x i)}
  let Q := fun a c : A => Fits a.val c.val
  have ch : Inevitable Q := by
    apply childrenGood b proper
    intro a c d p e
    cases d with
    | root _ _ => exact .dive e p
  have rep (i : Nat) : ∃ a : Nat, ∃ l : List A, x i = root a (l.map Subtype.val) := by
    cases e : x i with
    | root a v =>
      have lift (s : Plant) (h : s ∈ v) : ∃ j, Child s (x j) := ⟨i,by rw [e]; exact h⟩
      refine ⟨a,v.attach.map (fun s => (⟨s.val,lift _ s.property⟩ : A)),?_⟩
      rw [List.map_map]
      change root a v = root a (v.attach.map Subtype.val)
      simp
  let a := fun i => choose (rep i)
  let l := fun i => choose (choose_spec (rep i))
  have e (i) : x i = root (a i) ((l i).map Subtype.val) :=
    choose_spec (choose_spec (rep i))
  obtain ⟨f,inc,ok⟩ := risingPart a
  obtain ⟨i,j,h,p⟩ := Embeds.higman ch (fun k => l (f k))
  apply b.1 _ _ (inc h)
  rw [e (f i),e (f j)]
  exact .meet (ok h) (unpackList Subtype.val (fun _ _ s => s) p)

theorem exactRun (n : Nat) :
    Peak (fun k => ∃ x, Avoid Fits (fun i => Allowed (n+i)) k x) (run n) :=
  recordExact kruskal (fun i => ⟨pool (n+i) (n+i),fun _ h => h⟩)

/-- A letter is represented by its branching degree. The positive
root label marks the block, and all the other labels are zero. -/
def bud := root 0 []
def letter (a : Nat) := root 0 (List.replicate a bud)
def code (j : Nat) (w : List Nat) := root j (w.map letter)

theorem rootMem {a t h} {v : List Plant}
    (l : a ≤ t) (m : v.length ≤ t) (b : ∀ x ∈ v, x ∈ pool t h) :
    root a v ∈ pool t (h+1) := by
  rw [pool]
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le l),
    List.mem_map.mpr ⟨v,wordsMem m b,rfl⟩⟩

theorem within {j t w} (h : 3 ≤ t) (l : j ≤ t) (s : Words.Small t w) :
    Allowed t (code j w) := by
  have m : code j w ∈ pool t (t-3+1+1+1) := by
    apply rootMem l
    · rw [List.length_map]; exact s.1
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    apply rootMem (Nat.zero_le _)
    · rw [List.length_replicate]; exact s.2 _ ha
    intro y hy
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hy
    exact rootMem (Nat.zero_le _) (Nat.zero_le _) (fun _ e => by cases e)
  rw [show t-3+1+1+1 = t by omega] at m
  exact m

theorem letterReflect {a b} (p : Fits (letter a) (letter b)) : a ≤ b := by
  cases p with
  | meet _ r =>
    have h := r.short
    rwa [List.length_replicate,List.length_replicate] at h
  | dive e q =>
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp e
    cases q with
    | dive u => cases u
    | meet _ r =>
      have h := r.short
      rw [List.length_replicate,List.length_nil] at h
      omega

theorem rowReflect {x y : List Nat}
    (p : Embeds Fits (x.map letter) (y.map letter)) : Words.Fits x y := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => exact .nil
    | cons => cases p
  | cons b y ih =>
    cases x with
    | nil => exact Embeds.empty _
    | cons a x =>
      cases p with
      | drop q => exact .drop (ih q)
      | keep r q => exact .keep (letterReflect r) (ih q)

theorem tags : Coding Words.Fits Words.Small Fits Allowed code 3 := by
  refine ⟨fun h _ l s => within h l s,?_⟩
  intro i j x y hi _ p
  cases p with
  | meet l r => exact ⟨l,rowReflect r⟩
  | dive e q =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
    cases q with
    | meet h => omega
    | dive u s =>
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp u
      cases s with
      | meet h => omega
      | dive m => cases m

theorem packedBound {n : Nat} (h : 3 ≤ n) : bank Words.run n n - n ≤ run n := by
  obtain ⟨x,p,_⟩ := pack tags (f:=Words.run) (fun t => (Words.exactRun t).1)
    n n h (Nat.le_refl _)
  exact (exactRun n).2 _ ⟨x,p⟩

theorem aboveWords {n : Nat} (h : 3 ≤ n) : Words.run n < run n := by
  apply Nat.lt_of_lt_of_le _ (packedBound h)
  apply enrich _ (by omega)
  intro m l
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Words.extendsVector (by omega : 0 < m)
    (Nat.le_refl _))

theorem beatsInput {n : Nat} (h : 3 ≤ n) : n < run n :=
  have a : 0 < n := by omega
  Nat.lt_trans (Vectors.square n a)
    (Nat.lt_trans (Words.extendsVector a (Nat.le_refl _)) (aboveWords h))

end Garden

theorem fifthLarge : 4 ≤ fifthEntry :=
  Nat.le_trans fourthLarge (Nat.le_of_lt fifthWins)

theorem sixthWins : fifthEntry < sixthEntry :=
  Garden.beatsInput (Nat.le_trans (by decide : 3 ≤ 4) fifthLarge)

end
end TreeColors

/- ColorRamsey.lean -/
/-! Infinite Ramsey theorem, with the arity supplied as a parameter.
The construction fuses a sequence of successively thinned infinite sets. -/
namespace TreeColors
open Classical
noncomputable section
namespace Ramsey

def chunk : Nat → Rate → List Nat
  | 0,_ => []
  | k+1,f => f 0 :: chunk k (fun i => f (i+1))

theorem mapChunk (k : Nat) (f g : Rate) :
    (chunk k g).map f = chunk k (f ∘ g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [chunk,List.map_cons,ih,chunk]
    rfl

theorem increasingId : Increases id := fun _ _ h => h

theorem compose {f g} (a : Increases f) (b : Increases g) : Increases (f ∘ g) :=
  fun _ _ h => a (b h)

theorem weak {f} (a : Increases f) {i j} (p : i ≤ j) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le p with e|e
  · rw [e];exact Nat.le_refl _
  exact Nat.le_of_lt (a e)

theorem reflect {f} (a : Increases f) {i j} (p : f i < f j) : i < j :=
  Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt p (weak a h))

theorem infiniteFiber (f : Rate) {d : Nat} (b : ∀ i, f i < d) :
    ∃ p, Increases p ∧ ∃ c, ∀ i, f (p i) = c := by
  have h (k) : ∃ a ∈ List.range d, ∃ n ≥ k, f n = a :=
    ⟨_,List.mem_range.mpr (b k),k,Nat.le_refl _,rfl⟩
  obtain ⟨a,_,u⟩ := selectOften _ (fun a n => f n = a) h
  let p : Rate := Nat.rec (choose (u 0)) (fun _ j => choose (u (j+1)))
  refine ⟨p,increasesOfStep (fun i => (choose_spec (u (p i+1))).1),a,?_⟩
  intro i
  cases i with
  | zero => exact (choose_spec (u 0)).2
  | succ i => exact (choose_spec (u (p i+1))).2

abbrev Paint := List Nat → Nat
abbrev Stream := Subtype Increases

def RamseyAt (k : Nat) := ∀ (d : Nat) (C : Paint), (∀ l, C l < d) →
  ∃ f, Increases f ∧ ∃ c, ∀ g, Increases g → C (chunk k (f ∘ g)) = c

def Thin (k : Nat) (C : Paint) (s t : Stream) :=
  s.val 0 < t.val 0 ∧ (∀ i, ∃ j, s.val j = t.val i) ∧
  ∀ g, Increases g → C (s.val 0 :: chunk k (t.val ∘ g)) =
    C (s.val 0 :: chunk k t.val)

theorem thinExists {k d : Nat} {C : Paint} (r : RamseyAt k) (b : ∀ w, C w < d)
    (s : Stream) : ∃ t, Thin k C s t := by
  let tail := fun i => s.val (i+1)
  have a : Increases tail := fun i j h => s.property (Nat.succ_lt_succ h)
  obtain ⟨f,e,c,h⟩ := r d (fun l => C (s.val 0 :: l.map tail)) (fun _ => b _)
  refine ⟨⟨tail ∘ f,compose a e⟩,s.property (Nat.succ_pos (f 0)),
    fun i => ⟨_,rfl⟩,?_⟩
  intro g p
  have l := h g p
  have u := h id increasingId
  rw [mapChunk] at l u
  exact l.trans u.symm

theorem infinite (k : Nat) : RamseyAt k := by
  induction k with
  | zero =>
    intro _ C _
    exact ⟨id,increasingId,C [],fun _ _ => rfl⟩
  | succ k ih =>
    intro d C b
    let z : Nat → Stream :=
      Nat.rec ⟨id,increasingId⟩ (fun _ s => choose (thinExists ih b s))
    have step (i : Nat) : Thin k C (z i) (z (i+1)) := choose_spec (thinExists ih b (z i))
    let x := fun i => (z i).val 0
    have xi : Increases x := increasesOfStep (fun i => (step i).1)
    have reach (i j) (l : i ≤ j) : ∀ a, ∃ r, (z i).val r = (z j).val a := by
      induction l with
      | refl => exact fun a => ⟨a,rfl⟩
      | @step j _ e =>
        intro a
        obtain ⟨m,h⟩ := (step j).2.1 a
        obtain ⟨r,u⟩ := e m
        exact ⟨r,u.trans h⟩
    let dye := fun i => C (x i :: chunk k (z (i+1)).val)
    have fixColor (g : Rate) (l : Increases g) :
        C (chunk (k+1) (x ∘ g)) = dye (g 0) := by
      let t := z (g 0+1)
      have h (j : Nat) : ∃ r, t.val r = x (g (j+1)) :=
        reach (g 0+1) (g (j+1)) (l (Nat.succ_pos _)) 0
      obtain ⟨e,w⟩ := Classical.axiomOfChoice h
      have inc : Increases e := by
        intro a b u
        apply reflect t.property
        rw [w,w]
        exact xi (l (Nat.succ_lt_succ u))
      have eq : (fun i => (x ∘ g) (i+1)) = t.val ∘ e :=
        funext (fun i => (w i).symm)
      rw [chunk,eq]
      exact (step (g 0)).2.2 e inc
    obtain ⟨f,p,c,e⟩ := infiniteFiber dye (fun i => b _)
    exact ⟨x ∘ f,compose xi p,c,fun g h =>
      (fixColor (f ∘ g) (compose p h)).trans (e _)⟩

end Ramsey

end
end TreeColors

/- ColorParty.lean -/
/-! A relatively large homogeneous set problem. The input specifies
the number of colors, arity of subsets, and size offset independently. -/
namespace TreeColors
open Classical
noncomputable section
namespace Ramsey

def demand (n r : Nat) (f : Rate) := n + f 0 + r

/-- The first demanded entries of f form a homogeneous increasing set
below N. Every such finite selection extends to an increasing stream. -/
def Large (n r N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ f (demand n r f - 1) < N ∧
    ∃ c, ∀ g, Increases g → g (r-1) < demand n r f → C (chunk r (f ∘ g)) = c

def Counter (n r d N : Nat) :=
  ∃ C, (∀ l, C l < d) ∧ ¬ Large n r N C

def run (n r d : Nat) := peak (Counter n r d)

end Ramsey

def seventhEntry := Ramsey.run sixthEntry sixthEntry sixthEntry

namespace Ramsey

theorem lengthChunk (r : Nat) (f : Rate) : (chunk r f).length = r := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => rw [chunk,List.length_cons,ih]

theorem endChunk {r : Nat} (h : 0 < r) (f : Rate) :
    (chunk r f).getD (r-1) 0 = f (r-1) := by
  induction r generalizing f with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => rfl
    | succ r =>
      have p := ih (by omega) (fun i => f (i+1))
      exact (List.getD_cons_succ).trans p

theorem leChunk {r : Nat} {f : Rate} (a : Increases f) (j : Nat) (p : j ∈ chunk r f) :
    j ≤ f (r-1) := by
  induction r generalizing f with
  | zero => cases p
  | succ r ih =>
    rw [chunk] at p
    rcases List.mem_cons.mp p with e|e
    · rw [e];exact weak a (Nat.zero_le _)
    cases r with
    | zero => cases e
    | succ r =>
      exact ih (f:=fun i => f (i+1)) (fun _ _ l => a (Nat.succ_lt_succ l)) e

def clip (l : List (List Nat)) (C : Paint) : Paint :=
  fun w => if w ∈ l then C w else 0

theorem tables (l : List (List Nat)) (d : Nat) :
    ∃ L : List Paint, ∀ C : Paint, (∀ w, C w < d) → clip l C ∈ L := by
  induction l with
  | nil => exact ⟨[fun _ => 0],fun _ _ => List.mem_singleton.mpr (funext fun _ => by simp [clip])⟩
  | cons w l ih =>
    obtain ⟨L,h⟩ := ih
    let put := fun (p : Paint) v u => if u = w then v else p u
    refine ⟨L.flatMap (fun p => (List.range d).map (put p)),fun C b => ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨_,h C b,List.mem_map.mpr ⟨_,List.mem_range.mpr (b w),?_⟩⟩
    funext u
    by_cases e : u = w <;> simp [clip,put,e]

def tuples (r t : Nat) := words (List.range (t+1)) r

def observe (r : Nat) (X : Nat → Paint) : Paint :=
  fun l => X (l.getD (r-1) 0) l

def Legal (n r d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ l, C l < d) ∧ X i = clip (tuples r i) C) ∧
    ¬ Large n r N (observe r X)

theorem menus {r : Nat} (h : 0 < r) (n d : Nat) : Menus (Legal n r d) := by
  constructor
  · intro k m x y le e p
    constructor
    · intro i l
      rw [← e i l]
      exact p.1 i (by omega)
    rintro ⟨f,a,l,c,g⟩
    apply p.2
    refine ⟨f,a,Nat.lt_of_lt_of_le l le,c,?_⟩
    intro z s u
    have v : f (z (r-1)) < k := Nat.lt_of_le_of_lt (weak a (by omega)) l
    have w : (chunk r (f ∘ z)).getD (r-1) 0 < k := by
      rw [endChunk h]
      exact v
    unfold observe
    rw [e _ w]
    exact g z s u
  intro i
  obtain ⟨L,b⟩ := tables (tuples r i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,c,w⟩ := p.1 i l
  rw [w]
  exact b C c

theorem project {n r d N : Nat} (h : 0 < r) (p : Counter n r d N) :
    ∃ X, Legal n r d N X := by
  obtain ⟨C,b,e⟩ := p
  let X := fun i => clip (tuples r i) C
  refine ⟨X,fun _ _ => ⟨C,b,rfl⟩,?_⟩
  rintro ⟨f,a,l,c,g⟩
  apply e
  refine ⟨f,a,l,c,?_⟩
  intro z s u
  have v := g z s u
  have m : chunk r (f ∘ z) ∈ tuples r ((f ∘ z) (r-1)) :=
    wordsMem (Nat.le_of_eq (lengthChunk _ _)) (fun _ w => List.mem_range.mpr
      (Nat.lt_succ_of_le (leChunk (compose a s) _ w)))
  unfold observe at v
  rw [endChunk h] at v
  exact (ite_eq_left m).symm.trans v

/-- Finite relatively large Ramsey theorem. -/
theorem exactRun {n r d : Nat} (h : 0 < r) (l : 0 < d) :
    Peak (Counter n r d) (run n r d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n r d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Legal n r d m X := by
      obtain ⟨m,e,p⟩ := u j
      exact ⟨m,e,project h p⟩
    obtain ⟨X,p⟩ := compactPlay (menus h n d) many
    have small (w : List Nat) : observe r X w < d := by
      let i := w.getD (r-1) 0
      obtain ⟨C,c,e⟩ := (p (i+1)).1 i (Nat.lt_succ_self _)
      change X i w < d
      rw [e]
      unfold clip
      split
      · exact c w
      exact l
    obtain ⟨f,a,c,g⟩ := infinite r d (observe r X) small
    exact (p (f (demand n r f-1)+1)).2 ⟨f,a,Nat.lt_succ_self _,c,fun z s _ => g z s⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => l,fun ⟨_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

theorem strictlyDown {x : Rate} {m : Nat} (h : ∀ i, i < m → x (i+1) < x i) :
    m + x m ≤ x 0 := by
  induction m with
  | zero => exact Nat.zero_add _ ▸ Nat.le_refl _
  | succ m ih =>
    have a := ih (fun i l => h i (by omega))
    have e := h m (Nat.lt_succ_self _)
    omega

/-- The first two selected vectors must drop in some coordinate.
Using that coordinate as the color makes a large monochromatic set
impossible, even when coloring subsets of arbitrarily high arity. -/
theorem fromVector {d r n : Nat} (l : 0 < d) (h : 2 ≤ r) :
    Vectors.run d n ≤ run n r d := by
  obtain ⟨x,b,p⟩ := (Vectors.exactRun d n).1
  let k := Vectors.run d n
  have mark (i j : Nat) : ∃ a : Fin d, i < j → j < k → x j a < x i a := by
    by_cases v : i < j ∧ j < k
    · obtain ⟨a,e⟩ := Classical.not_forall.mp (p _ _ v.1 v.2)
      exact ⟨a,fun _ _ => Nat.lt_of_not_ge e⟩
    exact ⟨⟨0,l⟩,fun r s => False.elim (v ⟨r,s⟩)⟩
  let m := fun i j => choose (mark i j)
  let C := fun w : List Nat => (m (w.getD 0 0) (w.getD 1 0)).val
  have first (f : Rate) : C (chunk r f) = (m (f 0) (f 1)).val := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 2]
    rfl
  apply (exactRun (n:=n) (r:=r) (by omega) l).2 k
  refine ⟨C,fun _ => Fin.isLt _,?_⟩
  rintro ⟨f,a,e,c,g⟩
  change f (demand n r f - 1) < k at e
  have eq (i : Nat) (s : i ≤ n + f 0) : (m (f i) (f (i+1))).val = c := by
    let z := fun t => i+t
    have inc : Increases z := fun _ _ w => Nat.add_lt_add_left w _
    have u : z (r-1) < demand n r f := by unfold z demand; omega
    have q := g z inc u
    rw [first] at q
    exact q
  let j := m (f 0) (f 1)
  have lower : f 0 < k := Nat.lt_of_le_of_lt (weak a (Nat.zero_le _)) e
  have falls (i : Nat) (s : i < n + f 0 + 1) : x (f (i+1)) j < x (f i) j := by
    have u : f (i+1) < k :=
      Nat.lt_of_le_of_lt (weak a (by unfold demand;omega)) e
    have v : j = m (f i) (f (i+1)) :=
      Fin.ext ((eq 0 (Nat.zero_le _)).trans (eq i (by omega)).symm)
    rw [v]
    exact choose_spec (mark _ _) (a (Nat.lt_succ_self _)) u
  have z := strictlyDown (x:=fun i => x (f i) j) falls
  have w := b _ lower j
  change n+f 0+1 + x (f (n+f 0+1)) j ≤ x (f 0) j at z
  omega

end Ramsey

theorem sixthLarge : 4 ≤ sixthEntry :=
  Nat.le_trans fifthLarge (Nat.le_of_lt sixthWins)

theorem seventhWins : sixthEntry < seventhEntry :=
  have h := Nat.lt_of_lt_of_le (show 0 < 4 by decide) sixthLarge
  Nat.lt_of_lt_of_le (Vectors.square _ h)
    (Ramsey.fromVector h (Nat.le_trans (show 2 ≤ 4 by decide) sixthLarge))

theorem seventhScale : arrows sixthEntry (sixthEntry-2) sixthEntry < seventhEntry :=
  Nat.lt_of_lt_of_le (Vectors.above _ sixthLarge)
    (Ramsey.fromVector (Nat.lt_of_lt_of_le (by decide : 0 < 4) sixthLarge)
      (Nat.le_trans (show 2 ≤ 4 by decide) sixthLarge))

end
end TreeColors

/- ColorPlot.lean -/
/-! A common scale for the plot. One unit takes x to x with x−2
arrows applied to x. These definitions only measure the records. -/
namespace TreeColors
noncomputable section
namespace PlotScale

def unit (x : Nat) := arrows x (x-2) x

/-- Arrow functions grow strictly in the right argument, and for
positive inputs their values exceed their arguments. -/
theorem vertical {a : Nat} (h : 2 ≤ a) (k : Nat) :
    Increases (arrows a k) ∧ ∀ x, 1 ≤ x → x < arrows a k x := by
  induction k with
  | zero =>
    constructor
    · intro i j l
      exact Nat.mul_lt_mul_of_pos_left l (by omega : 0 < a)
    intro x p
    change x < a*x
    have t := Nat.mul_le_mul_right x h
    omega
  | succ k ih =>
    have up (i : Nat) : i < repeatOp (arrows a k) i 1 := by
      induction i with
      | zero => exact Nat.lt_succ_self _
      | succ i u => exact Nat.lt_of_le_of_lt u (ih.2 _ (by omega))
    exact ⟨increasesOfStep (fun i => ih.2 _ (Nat.lt_of_le_of_lt
        (Nat.zero_le i) (up i))),fun x _ => up x⟩

theorem level {a x : Nat} (h : 2 ≤ a) (k : Nat) :
    arrows a k x ≤ arrows a (k+1) x := by
  cases x with
  | zero =>
    cases k with
    | zero => exact (show a*0 ≤ 1 by rw [Nat.mul_zero];omega)
    | succ => exact Nat.le_refl _
  | succ x =>
    have p : x+1 ≤ arrows a (k+1) x := by
      cases x with
      | zero => exact Nat.le_refl _
      | succ x => exact (vertical h (k+1)).2 _ (Nat.succ_pos _)
    exact Ramsey.weak (vertical h k).1 p


theorem bases {a b : Nat} (h : 2 ≤ a) (l : a ≤ b) (k : Nat) :
    ∀ x y, x ≤ y → arrows a k x ≤ arrows b k y := by
  induction k with
  | zero => exact fun _ _ u => Nat.mul_le_mul l u
  | succ k ih =>
    intro x y u
    have step (j : Nat) : arrows a (k+1) j ≤ arrows b (k+1) j := by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j s => exact ih _ _ s
    exact Nat.le_trans (step x) (Ramsey.weak (vertical (Nat.le_trans h l) (k+1)).1 u)

theorem levels {a i j : Nat} (h : 2 ≤ a) (l : i ≤ j) (x : Nat) :
    arrows a i x ≤ arrows a j x := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (level h _)

theorem rise {x} (h : 4 ≤ x) : x < unit x :=
  (vertical (by omega : 2 ≤ x) (x-2)).2 _ (by omega)

theorem monotone {x y} (h : 4 ≤ x) (l : x ≤ y) : unit x ≤ unit y :=
  Nat.le_trans (bases (by omega : 2 ≤ x) l (x-2) _ _ l)
    (levels (by omega : 2 ≤ y) (by omega : x-2 ≤ y-2) y)

theorem iterBound {x} (h : 4 ≤ x) (i : Nat) : 4 ≤ repeatOp unit i x := by
  induction i with
  | zero => exact h
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (rise ih))

theorem atLeast {T : Operator} {f : Rate} (s : Improves T) (g : Grows f)
    (n : Nat) (m : 4 ≤ f n)
    (step : ∀ a, Grows a → 4 ≤ a n → unit (a n) < T a n) (i : Nat) :
    repeatOp unit (i+1) (f n) < repeatOp T (i+1) f n := by
  induction i with
  | zero => exact step f g m
  | succ i ih =>
    have b := iterBound m (i+1)
    exact Nat.lt_of_le_of_lt (monotone b (Nat.le_of_lt ih))
      (step _ (retained s g _) (Nat.le_trans b (Nat.le_of_lt ih)))

theorem iterPositive {T : Operator} {f : Rate} (s : Improves T) (g : Grows f)
    (n : Nat) (m : 4 ≤ f n)
    (step : ∀ a, Grows a → 4 ≤ a n → unit (a n) < T a n)
    {i : Nat} (p : 0 < i) : repeatOp unit i (f n) < repeatOp T i f n := by
  cases i with
  | zero => omega
  | succ k => exact atLeast s g n m step k

theorem secondStage (n : Nat) (f : Rate) (h : Grows f) (a : 4 ≤ f n) :
    unit (f n) < stage 2 f n := by
  let g := repeatOp promote (f n) f
  have p : f n < g n :=
    Nat.lt_of_lt_of_le (promotion f h n) (climb promotion h n (show 1 ≤ f n by omega))
  have b : arrows (f n) (f n) (f n) ≤ stage 1 f n :=
    scaleBound h a (f n) (f n) (g n) (Nat.le_of_lt p) (Nat.le_of_lt p)
  have u : unit (f n) ≤ arrows (f n) (f n) (f n) :=
    levels (by omega : 2 ≤ f n) (Nat.sub_le _ _) _
  exact Nat.lt_of_le_of_lt (Nat.le_trans u b)
    (overtake (everyStage 1) h (show 1 ≤ f n by omega))

theorem manyDiagonal {f : Rate} (h : Grows f) (n : Nat) (a : 4 ≤ f n) :
    repeatOp unit (f n) (f n) < diagonal f n := by
  have s := iterPositive (everyStage 2) h n a (secondStage n) (show 0 < f n by omega)
  have l : repeatOp (stage 2) (f n) f n < stage 3 f n :=
    overtake (everyStage 2) h (Nat.le_refl (f n))
  exact Nat.lt_of_lt_of_le (Nat.lt_trans s l) (stageOrder h n (by omega : 3 ≤ f n))

theorem manyTypes {f : Rate} (h : Grows f) (n : Nat) (a : 4 ≤ f n) :
    repeatOp unit (stack (f n) (f n)) (f n) < amplify f n := by
  have s (g : Rate) (b : Grows g) (l : 4 ≤ g n) : unit (g n) < diagonal g n :=
    Nat.lt_of_lt_of_le (secondStage n g b l) (stageOrder b n (by omega : 2 ≤ g n))
  rw [amplifyCount]
  exact iterPositive diagonalImproves h n a s (Nat.lt_of_lt_of_le
    (by omega : 0 < f n) (stackBase (by omega) _))

set_option exponentiation.threshold 600 in
theorem firstLarge : 4 ≤ entry :=
  Nat.le_trans (by decide +kernel : 4 ≤ 2^512) (Nat.le_of_lt (rises maskGrowth _))

set_option exponentiation.threshold 600 in
theorem secondJump : repeatOp unit entry entry < secondEntry :=
  manyDiagonal maskGrowth (2^512) firstLarge

set_option exponentiation.threshold 600 in
theorem thirdJump : repeatOp unit (stack secondEntry secondEntry) secondEntry < thirdEntry :=
  manyTypes secondGrowth (2^512) (Nat.le_trans firstLarge (Nat.le_of_lt secondWins))

theorem wordsGrow {n : Nat} (a : 4 ≤ n) : unit n < Words.run n :=
  Nat.lt_trans (Vectors.above _ a)
    (Words.extendsVector (by omega : 0 < n) (Nat.le_refl _))

theorem nextBank (f : Rate) (i n : Nat) :
    bank f (i+1) n = bank f i n + f (bank f i n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => exact ih _

theorem manyBlocks {f : Rate} (g : ∀ x, 4 ≤ x → unit x < f x)
    {n : Nat} (h : 4 ≤ n) {i : Nat} (a : 0 < i) :
    repeatOp unit i n < bank f i n - n := by
  have b (j : Nat) : repeatOp unit j n ≤ bank f j n := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rw [nextBank,repeatOp]
      have w := iterBound h j
      exact Nat.le_trans (monotone w ih) (Nat.le_trans (Nat.le_of_lt
        (g _ (Nat.le_trans w ih))) (Nat.le_add_left ..))
  cases i with
  | zero => omega
  | succ i =>
    rw [nextBank,repeatOp]
    have e := Nat.lt_of_le_of_lt (monotone (iterBound h i) (b i))
      (g _ (Nat.le_trans h (bankBase f i n)))
    have u := bankBase f i n
    omega

theorem fourthJump : unit thirdEntry < fourthEntry := fourthScale

theorem fifthJump : unit fourthEntry < fifthEntry := wordsGrow fourthLarge

theorem sixthJump : repeatOp unit fifthEntry fifthEntry < sixthEntry :=
  Nat.lt_of_lt_of_le (manyBlocks (fun _ h => wordsGrow h) fifthLarge
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) fifthLarge))
    (Garden.packedBound (Nat.le_trans (by decide : 3 ≤ 4) fifthLarge))

theorem seventhJump : unit sixthEntry < seventhEntry := seventhScale

end PlotScale

end
end TreeColors

/- ColorMachine.lean -/
/-! The largest output of a halting program. A program consists of a
recursive procedure and a main expression. Its cost is the total number of
syntax nodes in both. There are no large literals or comparison primitives. -/
namespace TreeColors
noncomputable section
namespace Machine

inductive Expr where
  | zero | x | y | z
  | inc (e : Expr)
  | dec (e : Expr)
  | mul (e f : Expr)
  | test (e t f : Expr)
  | call (e f g : Expr)

open Expr

def cost : Expr → Nat
  | zero | x | y | z => 1
  | inc e | dec e => cost e + 1
  | mul e f => cost e + cost f + 1
  | test e f g | call e f g => cost e + cost f + cost g + 1

/-- A finite derivation is the evidence of termination. At a test
only the selected branch has to halt. -/
inductive Eval (p : Expr) : Expr → Nat → Nat → Nat → Nat → Prop
  | lit {a b c} : Eval p zero a b c 0
  | vx {a b c} : Eval p x a b c a
  | vy {a b c} : Eval p y a b c b
  | vz {a b c} : Eval p z a b c c
  | up {e a b c u} : Eval p e a b c u → Eval p (inc e) a b c (u+1)
  | down {e a b c u} : Eval p e a b c u → Eval p (dec e) a b c (u-1)
  | product {e f a b c u v} : Eval p e a b c u → Eval p f a b c v →
      Eval p (mul e f) a b c (u*v)
  | yes {e f g a b c u} : Eval p e a b c 0 → Eval p f a b c u →
      Eval p (test e f g) a b c u
  | no {e f g a b c u v} : Eval p e a b c (v+1) → Eval p g a b c u →
      Eval p (test e f g) a b c u
  | run {e f g a b c i j k u} : Eval p e a b c i → Eval p f a b c j →
      Eval p g a b c k → Eval p p i j k u → Eval p (call e f g) a b c u

def Output (n v : Nat) :=
  ∃ p e, cost p + cost e ≤ n ∧ Eval p e n 0 0 v

def best (n : Nat) := peak (Output n)

end Machine

def eighthEntry := Machine.best seventhEntry

namespace Machine
open Expr

theorem unique {p e a b c u} (h : Eval p e a b c u) :
    ∀ {v}, Eval p e a b c v → u = v := by
  induction h with
  | lit | vx | vy | vz => intro v t; cases t; rfl
  | up _ ih =>
    intro v t
    cases t with
    | up h => exact congrArg (fun j => j+1) (ih h)
  | down _ ih =>
    intro v t
    cases t with
    | down h => exact congrArg (fun j => j-1) (ih h)
  | product _ _ i j =>
    intro v t
    cases t with
    | product h l => rw [i h,j l]
  | yes _ _ i j =>
    intro v t
    cases t with
    | yes _ l => exact j l
    | no h _ => cases i h
  | no _ _ i j =>
    intro v t
    cases t with
    | no _ l => exact j l
    | yes h _ => cases i h
  | run _ _ _ _ i j k z =>
    intro v t
    cases t with
    | run h l m w =>
      rw [← i h,← j l,← k m] at w
      exact z w

theorem costs (e : Expr) : 0 < cost e := by cases e <;> simp [cost]

def leaves := [zero,x,y,z]

def layer (l : List Expr) : List Expr :=
  leaves ++ (l.map inc ++ l.map dec) ++
    l.flatMap (fun e => l.map (mul e)) ++
    l.flatMap (fun e => l.flatMap (fun f => l.map (test e f) ++ l.map (call e f)))

def pool : Nat → List Expr
  | 0 => []
  | n+1 => layer (pool n)

theorem cover (n : Nat) (e : Expr) (h : cost e ≤ n) : e ∈ pool n := by
  induction n generalizing e with
  | zero => exact False.elim (Nat.not_le_of_lt (costs e) h)
  | succ n ih =>
    rw [pool,layer]
    simp only [List.mem_append,List.mem_map,List.mem_flatMap]
    cases e with
    | zero => left; left; left; exact List.mem_cons_self
    | x => left; left; left; simp [leaves]
    | y => left; left; left; simp [leaves]
    | z => left; left; left; simp [leaves]
    | inc e =>
      rw [cost] at h
      exact .inl (.inl (.inr (.inl ⟨e,ih e (by omega),rfl⟩)))
    | dec e =>
      rw [cost] at h
      exact .inl (.inl (.inr (.inr ⟨e,ih e (by omega),rfl⟩)))
    | mul e f =>
      rw [cost] at h
      exact .inl (.inr ⟨e,ih e (by omega),f,ih f (by omega),rfl⟩)
    | test e f g =>
      rw [cost] at h
      exact .inr ⟨e,ih e (by omega),f,ih f (by omega),
        .inl ⟨g,ih g (by omega),rfl⟩⟩
    | call e f g =>
      rw [cost] at h
      exact .inr ⟨e,ih e (by omega),f,ih f (by omega),
        .inr ⟨g,ih g (by omega),rfl⟩⟩

/-- A finite family of partial functions has a bounded range on
one input. This argument never tries to decide termination. -/
theorem boundOn {A : Type} (l : List A) (P : A → Nat → Prop)
    (single : ∀ a i j, P a i → P a j → i = j) :
    ∃ b, ∀ a ∈ l, ∀ v, P a v → v ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨b,u⟩ := ih
    by_cases t : ∃ v, P a v
    · obtain ⟨v,s⟩ := t
      refine ⟨b+v,?_⟩
      intro r e w h
      rcases List.mem_cons.mp e with eq|eq
      · subst r; rw [single _ _ _ h s]; exact Nat.le_add_left ..
      exact Nat.le_trans (u r eq w h) (Nat.le_add_right ..)
    refine ⟨b,?_⟩
    intro r e w h
    rcases List.mem_cons.mp e with eq|eq
    · subst r; exact False.elim (t ⟨w,h⟩)
    exact u r eq w h

theorem bestSpec {n} (h : 2 ≤ n) : Peak (Output n) (best n) := by
  let pairs := (pool n).flatMap (fun p => (pool n).map (Prod.mk p))
  obtain ⟨b,u⟩ := boundOn pairs (fun t => Eval t.1 t.2 n 0 0)
    (fun _ _ _ a c => unique a c)
  apply hasPeak (b:=b)
  · rintro v ⟨p,e,l,w⟩
    exact u (p,e) (List.mem_flatMap.mpr ⟨p,cover n p (by omega),List.mem_map.mpr
      ⟨e,cover n e (by omega),rfl⟩⟩) v w
  exact ⟨0,zero,zero,h,.lit⟩

theorem exceed {n p e v} (h : cost p + cost e < n)
    (r : Eval p e n 0 0 v) : v < best n := by
  have u := costs p
  have w := costs e
  apply (bestSpec (by omega : 2 ≤ n)).2 (v+1)
  exact ⟨p,inc e,by rw [cost];omega,.up r⟩

theorem escapes (p e : Expr) {n} (h : cost p + cost e < n) :
    ¬Eval p e n 0 0 (best n) := fun r => Nat.lt_irrefl _ (exceed h r)

end Machine

end
end TreeColors

/- ColorMachineScale.lean -/
/-! A fixed procedure using only variable access, zero, unit changes,
tests, multiplication, and recursion. It has two modes. -/
namespace TreeColors
noncomputable section
namespace Machine
open Expr

/-- The second argument selects iteration (zero) or the arrow
recursion (rank plus one). -/
def routine := test y
  (test z x (call (call x (dec x) x) zero (dec z)))
  (test (dec y) (mul x z)
    (test z (inc zero) (call x (dec y) (call x y (dec z)))))

def main := call x zero (call x (dec x) x)

theorem exactSize : cost routine + cost main = 41 := by decide +kernel

theorem small : cost routine + cost main < 64 :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq exactSize) (by decide)

theorem rankRun (k b a : Nat) : Eval routine routine a (k+1) b (arrows a k b) := by
  induction k generalizing b with
  | zero => exact .no .vy (.yes (.down .vy) (.product .vx .vz))
  | succ k ih =>
    induction b with
    | zero => exact .no .vy (.no (.down .vy) (.yes .vz (.up .lit)))
    | succ b hb =>
      exact .no .vy (.no (.down .vy) (.no .vz
        (.run .vx (.down .vy) (.run .vx .vy (.down .vz) hb) (ih _))))

theorem unitRun {a : Nat} (l : 4 ≤ a) (b c : Nat) :
    Eval routine (call x (dec x) x) a b c (PlotScale.unit a) := by
  apply Eval.run .vx (.down .vx) .vx
  rw [show a-1 = a-2+1 by omega]
  exact rankRun _ _ _

theorem outerRun {a : Nat} (h : 4 ≤ a) (k : Nat) :
    Eval routine routine a 0 k (repeatOp PlotScale.unit k a) := by
  induction k generalizing a with
  | zero => exact .yes .vy (.yes .vz .vx)
  | succ k ih =>
    rw [Vectors.turn]
    have t := PlotScale.rise h
    exact .yes .vy (.no .vz
      (.run (unitRun h ..) .lit (.down .vz) (ih (by omega))))

theorem demonstration {n} (h : 4 ≤ n) :
    Eval routine main n 0 0 (repeatOp PlotScale.unit (PlotScale.unit n) n) :=
  .run .vx .lit (unitRun h ..) (outerRun h _)

theorem lower {n} (h : 64 ≤ n) :
    repeatOp PlotScale.unit (PlotScale.unit n) n < best n :=
  exceed (Nat.lt_of_lt_of_le small h) (demonstration (by omega))

end Machine

namespace PlotScale

theorem steps {n} (h : 4 ≤ n) {k : Nat} (p : 0 < k) : n < repeatOp unit k n := by
  have b (i : Nat) : n+i ≤ repeatOp unit i n := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (rise (iterBound h i))
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right p) (b k)

theorem baseLarge : 64 ≤ seventhEntry :=
  Nat.le_trans (Nat.le_trans (by decide +kernel : 64 ≤ 2^512)
    (Nat.le_of_lt (rises maskGrowth _))) (Nat.le_of_lt (Nat.lt_trans secondWins
      (Nat.lt_trans thirdWins (Nat.lt_trans fourthWins (Nat.lt_trans fifthWins
        (Nat.lt_trans sixthWins seventhWins))))))

theorem eighthJump : repeatOp unit (unit seventhEntry) seventhEntry < eighthEntry :=
  Machine.lower baseLarge

end PlotScale

theorem seventhLarge : 4 ≤ seventhEntry :=
  Nat.le_trans sixthLarge (Nat.le_of_lt seventhWins)

theorem eighthWins : seventhEntry < eighthEntry :=
  Nat.lt_trans (PlotScale.steps seventhLarge (Nat.lt_trans
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) seventhLarge) (PlotScale.rise seventhLarge)))
    PlotScale.eighthJump

end
end TreeColors

/- ColorQuery.lean -/
/-! Query complexity of Boolean functions on Cantor space. An adaptive
query tree is free to inspect positions in any order. -/
namespace TreeColors
open Classical
noncomputable section
namespace Query

abbrev Tape := Nat → Bool

inductive Tree where
  | leaf (b : Bool)
  | ask (i : Nat) (left right : Tree)

def eval : Tree → Tape → Bool
  | .leaf b,_ => b
  | .ask i p q,x => if x i then eval q x else eval p x

def height : Tree → Nat
  | .leaf _ => 0
  | .ask _ p q => max (height p) (height q) + 1

def trace : Tree → Tape → List Nat
  | .leaf _,_ => []
  | .ask i p q,x => i :: (if x i then trace q x else trace p x)

theorem traceBound (t : Tree) (x : Tape) : (trace t x).length ≤ height t := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask i p q a b =>
    rw [trace,height,List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.le_trans b (Nat.le_max_right ..)
    exact Nat.le_trans a (Nat.le_max_left ..)

theorem same (t : Tree) (x y : Tape) (h : ∀ i ∈ trace t x, x i = y i) :
    eval t x = eval t y := by
  induction t with
  | leaf => rfl
  | ask i p q a b =>
    rw [trace] at h
    have z := h i List.mem_cons_self
    rw [eval,eval,← z]
    by_cases w : x i = true
    · rw [ite_eq_left w] at h ⊢
      rw [ite_eq_left w]
      exact b (fun j l => h j (List.mem_cons_of_mem _ l))
    rw [ite_eq_right w] at h ⊢
    rw [ite_eq_right w]
    exact a (fun j l => h j (List.mem_cons_of_mem _ l))

def One (i : Nat) : Tape := fun t => decide (i = t)
def Blank : Tape := fun _ => false

theorem sensitive {t : Tree} {k : Nat}
    (h : ∀ i < k, eval t Blank ≠ eval t (One i)) : k ≤ height t := by
  have sub : List.range k ⊆ trace t Blank := by
    intro i l
    apply Classical.byContradiction
    intro no
    apply h i (List.mem_range.mp l)
    apply same
    intro j p
    have w : i ≠ j := fun e => no (e.symm ▸ p)
    simp [Blank,One,w]
  have u := (List.nodup_range (n:=k)).length_le_of_subset sub
  rw [List.length_range] at u
  exact Nat.le_trans u (traceBound t Blank)

def Local (f : Tape → Bool) :=
  ∀ x, ∃ n, ∀ y, Agree n x y → f x = f y

def Uniform (f : Tape → Bool) (k : Nat) :=
  ∀ x y, Agree k x y → f x = f y

/-- Compactness: pointwise finite dependence on bits implies a
uniform prefix length. -/
theorem uniform {f} (p : Local f) : ∃ k, Uniform f k := by
  let P := fun k x => ∃ y, Agree k x y ∧ f x ≠ f y
  have m : Menus P := by
    constructor
    · rintro i j x y l e ⟨z,s,b⟩
      by_cases r : f x = f y
      · exact ⟨z,fun t w => (e t w).symm.trans (s t (by omega)),r ▸ b⟩
      exact ⟨x,fun t w => (e t w).symm,Ne.symm r⟩
    exact fun i => ⟨[true,false],fun {_ x} _ _ => by cases x i <;> simp⟩
  apply Classical.byContradiction
  intro no
  have v (j : Nat) : ∃ k ≥ j, ∃ x, P k x := by
    refine ⟨j,Nat.le_refl _,?_⟩
    apply Classical.byContradiction
    exact fun h => no ⟨j,fun x y e => Classical.byContradiction
      (fun r => h ⟨x,y,e,r⟩)⟩
  obtain ⟨x,s⟩ := compactPlay m v
  obtain ⟨k,b⟩ := p x
  obtain ⟨y,e,d⟩ := s k
  exact d (b y e)

def write (k : Nat) (b : Bool) (x : Tape) : Tape :=
  fun j => if j = k then b else x j

def table : Nat → (Tape → Bool) → Tree
  | 0,f => .leaf (f Blank)
  | k+1,f => .ask k (table k (f ∘ write k false)) (table k (f ∘ write k true))

theorem tableHeight (k : Nat) (f : Tape → Bool) : height (table k f) = k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [table,height,ih,ih,Nat.max_self]

theorem tableOK {k f} (h : Uniform f k) (x : Tape) : eval (table k f) x = f x := by
  induction k generalizing f with
  | zero => exact h Blank x (fun _ l => False.elim (Nat.not_lt_zero _ l))
  | succ k ih =>
    have a (b) : Uniform (f ∘ write k b) k := by
      intro s t e
      apply h
      intro j l
      by_cases w : j = k
      · simp [write,w]
      simp only [write,ite_eq_right w]
      exact e j (by omega)
    have eq (b) (e : x k = b) : write k b x = x := by
      funext j
      by_cases w : j = k
      · simp [write,w,e]
      exact ite_eq_right w
    rw [table,eval,ih (a true),ih (a false)]
    cases e : x k <;> simp [eq _ e]

def Depth (f : Tape → Bool) (k : Nat) :=
  ∃ t, (∀ x, eval t x = f x) ∧ height t = k

def Optimal (f : Tape → Bool) (k : Nat) := Depth f k ∧ ∀ j, Depth f j → k ≤ j

theorem attainable {f} (h : Local f) : ∃ k, Optimal f k := by
  obtain ⟨b,r⟩ := uniform h
  exact naturalsLeast (Depth f) ⟨b,table b f,tableOK r,tableHeight b f⟩

end Query

end
end TreeColors

/- ColorStream.lean -/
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

/- ColorHydra.lean -/
/-! A hydra battle indexed by well-founded trees with countable fans.
The clock controls both the number of copies and the branch of a fan.
The score takes a maximum over every attack order. -/
namespace TreeColors
noncomputable section
namespace Hydra

inductive Head where
  | tip
  | grow (h : Head)
  | fan (f : Nat → Head)

open Head

def spawn (t : Nat) : Head → List Head
  | tip => []
  | grow h => List.replicate (t+1) h
  | fan f => [f t]

inductive Move (t : Nat) : List Head → List Head → Prop
  | cut {h s} : Move t (h::s) (spawn t h ++ s)
  | pass {h s u} : Move t s u → Move t (h::s) (h::u)

inductive Battle : List Head → Nat → Nat → Prop
  | done {t} : Battle [] t t
  | step {s u t m} : Move t s u → Battle u (t+1) m → Battle s t m

/-- The operation on the left determines the shape of the fan and
the operation on the right gives the initial head in every branch. -/
def lift : Head → Head → Head
  | tip => grow
  | grow h => fun a => fan (fun t => repeatOp (lift h) (t+1) a)
  | fan f => fun a => fan (fun t => lift (f t) a)

def crown (k : Nat) := repeatOp (fun h => lift h tip) k tip
def summit := fan crown

def run (n : Nat) :=
  peak (fun m => Battle (List.replicate n summit) n m) - n

end Hydra

def tenthEntry := Hydra.run ninthEntry

namespace Hydra
open Head

/-- Forget the clock and permit arbitrary choices of time. -/
def Next (u s : List Head) := ∃ t, Move t s u

theorem split {t u} (a b : List Head) (r : Move t (a ++ b) u) :
    (∃ a', Move t a a' ∧ u = a' ++ b) ∨ (∃ b', Move t b b' ∧ u = a ++ b') := by
  induction a generalizing u with
  | nil => exact .inr ⟨_,r,rfl⟩
  | cons h s ih =>
    rw [List.cons_append] at r
    cases r with
    | cut =>
      exact .inl ⟨_,.cut,(List.append_assoc ..).symm⟩
    | pass p =>
      rcases ih p with ⟨w,q,rfl⟩ | ⟨w,q,rfl⟩
      · exact .inl ⟨_,.pass q,rfl⟩
      exact .inr ⟨_,q,rfl⟩

theorem emptyAcc : Acc Next [] := by
  constructor
  rintro _ ⟨_,r⟩
  cases r

theorem joined {a b : List Head} (p : Acc Next a) (q : Acc Next b) : Acc Next (a ++ b) := by
  induction p generalizing b with
  | intro a _ left =>
    induction q with
    | intro b sub right =>
      constructor
      rintro u ⟨t,r⟩
      rcases split a b r with ⟨w,e,rfl⟩ | ⟨w,e,rfl⟩
      · exact left w ⟨t,e⟩ (.intro b sub)
      exact right w ⟨t,e⟩

theorem copies {h : Head} (a : Acc Next [h]) (k : Nat) :
    Acc Next (List.replicate k h) := by
  induction k with
  | zero => exact emptyAcc
  | succ k ih => rw [List.replicate_succ]; exact joined a ih

theorem oneHead (h : Head) : Acc Next [h] := by
  induction h with
  | tip =>
    constructor
    rintro _ ⟨t,r⟩
    cases r with
    | cut => exact emptyAcc
    | pass p => cases p
  | grow h ih =>
    constructor
    rintro _ ⟨t,r⟩
    cases r with
    | cut => rw [List.append_nil]; exact copies ih (t+1)
    | pass p => cases p
  | fan f ih =>
    constructor
    rintro _ ⟨t,r⟩
    cases r with
    | cut => exact ih t
    | pass p => cases p

theorem termination : WellFounded Next := by
  constructor
  intro s
  induction s with
  | nil => exact emptyAcc
  | cons h _ ih => exact joined (oneHead h) ih

def choices (t : Nat) : List Head → List (List Head)
  | [] => []
  | h::s => (spawn t h ++ s) :: (choices t s).map (List.cons h)

theorem choicesExact (t : Nat) (s u : List Head) :
    u ∈ choices t s ↔ Move t s u := by
  induction s generalizing u with
  | nil => exact ⟨fun r => (by cases r),fun r => (by cases r)⟩
  | cons h s ih =>
    rw [choices,List.mem_cons,List.mem_map]
    constructor
    · rintro (rfl|⟨v,p,rfl⟩)
      · exact .cut
      exact .pass ((ih v).mp p)
    intro p
    cases p with
    | cut => exact .inl rfl
    | pass q => exact .inr ⟨_,(ih _).mpr q,rfl⟩

/-- Turn a list of local bounds into one uniform numerical bound. -/
theorem common {A : Type} (l : List A) (P : A → Nat → Prop)
    (h : ∀ a ∈ l, ∃ b, ∀ i, P a i → i ≤ b) :
    ∃ b, ∀ a ∈ l, ∀ i, P a i → i ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨b,u⟩ := h a List.mem_cons_self
    obtain ⟨c,v⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨b+c,?_⟩
    intro x m i p
    rcases List.mem_cons.mp m with e|e
    · subst x
      exact Nat.le_trans (u i p) (Nat.le_add_right ..)
    exact Nat.le_trans (v x e i p) (Nat.le_add_left ..)

theorem exactStop (s : List Head) (t : Nat) : Peak (Battle s t) (peak (Battle s t)) := by
  induction s using termination.induction generalizing t with
  | h s ih =>
    cases s with
    | nil =>
      exact hasPeak (b:=t) (fun _ p => by cases p with
        | done => exact Nat.le_refl _
        | step r _ => cases r) ⟨_,.done⟩
    | cons a s =>
      have localBound (u) (m : u ∈ choices t (a::s)) :
          ∃ b, ∀ i, Battle u (t+1) i → i ≤ b :=
        ⟨_,(ih u ⟨t,(choicesExact _ _ _).mp m⟩ (t+1)).2⟩
      obtain ⟨b,v⟩ := common (choices t (a::s)) (fun u => Battle u (t+1)) localBound
      apply hasPeak (b:=b)
      · intro i p
        cases p with
        | step r q => exact v _ ((choicesExact _ _ _).mpr r) i q
      exact ⟨_,.step .cut (ih _ ⟨t,.cut⟩ (t+1)).1⟩

/-- Finish every offspring of the leftmost head before attacking the
remaining heads. -/
def clock : Head → Rate
  | tip => fun t => t+1
  | grow h => fun t => repeatOp (clock h) (t+1) (t+1)
  | fan f => fun t => clock (f t) (t+1)

theorem laterTime (h : Head) (t : Nat) : t < clock h t := by
  induction h generalizing t with
  | tip => exact Nat.lt_succ_self _
  | grow h ih =>
    exact Nat.le_trans (Nat.le_add_right (t+1) (t+1))
      (Vectors.iterGE ih (t+1) (t+1))
  | fan f ih => exact Nat.lt_trans (Nat.lt_succ_self _) (ih _ _)

theorem appendMove {s u t} (p : Move t s u) (v : List Head) :
    Move t (s ++ v) (u ++ v) := by
  induction p with
  | cut => rw [List.append_assoc]; exact .cut
  | pass _ ih => exact .pass ih

theorem appendBattle {s u t m n} (p : Battle s t m) (q : Battle u m n) :
    Battle (s ++ u) t n := by
  induction p with
  | done => exact q
  | step r _ ih => exact .step (appendMove r _) (ih q)

theorem repeatBattle {h : Head} (p : ∀ t, Battle [h] t (clock h t)) (k t : Nat) :
    Battle (List.replicate k h) t (repeatOp (clock h) k t) := by
  induction k generalizing t with
  | zero => exact .done
  | succ k ih =>
    rw [List.replicate_succ,Vectors.turn]
    exact appendBattle (p t) (ih _)

theorem strategy (h : Head) (t : Nat) : Battle [h] t (clock h t) := by
  induction h generalizing t with
  | tip => exact .step .cut .done
  | grow h ih =>
    apply Battle.step Move.cut
    rw [List.append_nil]
    exact repeatBattle ih (t+1) (t+1)
  | fan f ih => exact .step .cut (ih t (t+1))

theorem lower (n : Nat) : repeatOp (clock summit) n n - n ≤ run n :=
  Nat.sub_le_sub_right ((exactStop (List.replicate n summit) n).2 _
    (repeatBattle (strategy summit) n n)) n

end Hydra

end
end TreeColors

/- ColorHydraScale.lean -/
/-! A uniform lower bound for the hydra clock. -/
namespace TreeColors
noncomputable section
namespace Hydra
open Head Vectors

def AtLeast (h : Head) (d : Nat) :=
  ∀ n t, n ≤ t → finish d n ≤ clock h t

theorem starts (h : Head) : AtLeast h 0 :=
  fun _ t l => Nat.lt_of_le_of_lt l (laterTime h t)

theorem growLevel {h d} (a : AtLeast h d) : AtLeast (grow h) (d+1) := by
  intro n t l
  have it (i : Nat) : repeatOp (finish d) i n ≤ repeatOp (clock h) i (t+1) := by
    induction i with
    | zero => exact Nat.le.step l
    | succ i ih => exact a _ _ ih
  have room (i j : Nat) (e : i ≤ j) :
      repeatOp (clock h) i (t+1) ≤ repeatOp (clock h) j (t+1) := by
    induction e with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (laterTime h _))
  exact Nat.le_trans (it (n+1)) (room _ _ (Nat.succ_le_succ l))

theorem dimension {m k} (l : m ≤ k) (n : Nat) : finish m n ≤ finish k n := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step d e ih =>
    have u := iterGE (further d) n (finish d n)
    apply Nat.le_trans ih
    change finish d n ≤ repeatOp (finish d) (n+1) n
    rw [turn]
    exact Nat.le_trans (Nat.le_add_right _ _) u

theorem weaker {h m k} (l : m ≤ k) (p : AtLeast h k) : AtLeast h m :=
  fun n t u => Nat.le_trans (dimension l n) (p n t u)

theorem elevate (b : Head) {h d} (a : AtLeast h d) : AtLeast (lift b h) (d+1) := by
  induction b generalizing h d with
  | tip => exact growLevel a
  | grow b ih =>
    intro n t l
    have iter (k : Nat) : AtLeast (repeatOp (lift b) k h) (d+k) := by
      induction k with
      | zero => exact a
      | succ k u => exact ih u
    exact weaker (by omega : d+1 ≤ d+(t+1)) (iter (t+1)) n (t+1) (by omega)
  | fan f ih =>
    intro n t l
    exact ih t a n (t+1) (by omega)

theorem levels (b h : Head) (k : Nat) : AtLeast (repeatOp (lift b) k h) k := by
  induction k with
  | zero => exact starts h
  | succ k ih => exact elevate b ih

/-- Two nested ordinal constructors already contain an unbounded
diagonal of the finite-dimensional strategies. -/
theorem big (p b h : Head) (n t : Nat) (l : n ≤ t) :
    finish n n ≤ clock (lift (lift p b) h) t := by
  induction p generalizing b n t with
  | tip =>
    exact weaker (by omega : n ≤ t+1) (levels b h (t+1)) n (t+1) (by omega)
  | grow p ih => exact ih (repeatOp (lift p) t b) n (t+1) (by omega)
  | fan f ih => exact ih t b n (t+1) (by omega)

theorem atSummit {n : Nat} (h : 2 ≤ n) : finish n n ≤ clock summit n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at hk
  subst n
  exact big (crown k) tip tip (k+2) (k+3) (Nat.le.step (Nat.le_refl _))

theorem extra (r n : Nat) (h : 4 ≤ n) :
    arrows n (r+1) n < finish (r+3) n - n := by
  let t := repeatOp (finish (r+2)) n n
  have g := grows r
  have a : arrows n (r+1) n ≤ t := by
    have u := compareRepeats (grows (0+r)) (Vectors.scale h r 0)
      (by omega : 1 ≤ n) (Nat.le_refl _) n
    rw [Nat.zero_add] at u
    exact u
  have b : n ≤ t := longer g n (Nat.zero_le n)
  have c : t+t+1 ≤ finish (r+3) n := by
    rw [finish]
    exact double (r+1) t
  omega

theorem beats {n} (h : 4 ≤ n) : PlotScale.unit n < clock summit n - n := by
  have d := extra (n-3) n h
  rw [show n-3+3 = n by omega,show n-3+1 = n-2 by omega] at d
  exact Nat.lt_of_lt_of_le d (Nat.sub_le_sub_right (atSummit (by omega)) n)

theorem duration (k n : Nat) :
    bank (fun t => clock summit t - t) k n = repeatOp (clock summit) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [bank,turn]
    dsimp only
    rw [Nat.add_sub_of_le (Nat.le_of_lt (laterTime _ _))]
    exact ih _

theorem longBattle {n} (h : 4 ≤ n) : repeatOp PlotScale.unit n n < run n := by
  have b := PlotScale.manyBlocks (f:=fun t => clock summit t - t)
    (fun _ l => beats l) h (by omega : 0 < n)
  rw [duration] at b
  exact Nat.lt_of_lt_of_le b (lower _)

end Hydra

theorem ninthLarge : 64 ≤ ninthEntry :=
  Nat.le_trans eighthLarge (Nat.le_of_lt ninthWins)

namespace PlotScale

theorem tenthJump : repeatOp unit ninthEntry ninthEntry < tenthEntry :=
  Hydra.longBattle (Nat.le_trans (by decide : 4 ≤ 64) ninthLarge)

end PlotScale

theorem tenthWins : ninthEntry < tenthEntry :=
  Nat.lt_trans (PlotScale.steps (Nat.le_trans (by decide : 4 ≤ 64) ninthLarge)
    (Nat.lt_of_lt_of_le (by decide : 0 < 64) ninthLarge)) PlotScale.tenthJump

end
end TreeColors

/- ColorRewrite.lean -/
/-! In a deterministic reduction system, reversing rules cannot
shorten a path to a normal form. -/
namespace TreeColors
open Classical
noncomputable section

def minimum (P : Nat → Prop) : Nat :=
  if h : ∃ i, P i then choose (naturalsLeast P h) else 0

theorem minimumSpec {P : Nat → Prop} (h : ∃ i, P i) :
    P (minimum P) ∧ ∀ j, P j → minimum P ≤ j := by
  unfold minimum
  rw [dite_eq_left h]
  exact choose_spec (naturalsLeast P h)

namespace Rewrite

inductive Path {A : Type} (R : A → A → Prop) : Nat → A → A → Prop
  | stay {a} : Path R 0 a a
  | via {k a b c} : R a b → Path R k b c → Path R (k+1) a c

def Both {A : Type} (R : A → A → Prop) (a b : A) := R a b ∨ R b a

def distance {A : Type} (R : A → A → Prop) (a b : A) :=
  minimum (fun k => Path (Both R) k a b)

def Deterministic {A : Type} (R : A → A → Prop) :=
  ∀ {a b c}, R a b → R a c → b = c

def Terminal {A : Type} (R : A → A → Prop) (z : A) := ∀ x, ¬R z x

section
variable {A : Type} {R : A → A → Prop} {a b z : A} {j k : Nat}

theorem chain (p : Path R j a b) (q : Path R k b z) : Path R (j+k) a z := by
  induction p with
  | stay => rw [Nat.zero_add]; exact q
  | via e _ ih => rw [Nat.succ_add]; exact .via e (ih q)

theorem convert (p : Path R k a b) : Path (Both R) k a b := by
  induction p with
  | stay => exact .stay
  | via e _ ih => exact .via (.inl e) ih

theorem noShortcut (d : Deterministic R) (s : Terminal R z)
    (f : Path R j a z) (p : Path (Both R) k a z) : j ≤ k := by
  induction p generalizing j with
  | stay =>
    cases f with
    | stay => exact Nat.le_refl _
    | via e => exact False.elim (s _ e)
  | via e _ ih =>
    rcases e with h|h
    · cases f with
      | stay => exact Nat.zero_le _
      | via g q =>
        obtain rfl := d h g
        exact Nat.succ_le_succ (ih s q)
    have t := ih s (.via h f)
    omega

theorem exactDistance (d : Deterministic R) (s : Terminal R z)
    (f : Path R k a z) : distance R a z = k := by
  obtain ⟨l,r⟩ := minimumSpec (P:=fun j => Path (Both R) j a z) ⟨k,convert f⟩
  exact Nat.le_antisymm (r k (convert f)) (noShortcut (R:=R) d s f l)

end

/-- Five constructors for states. All data are zero, successor,
empty lists and cons. There are no state-valued arguments. -/
inductive State where
  | start (x r : Nat)
  | run (a b : Nat) (ks : List Nat) (r : Nat)
  | mult (a b c : Nat) (ks : List Nat) (r : Nat)
  | plus (a b c d : Nat) (ks : List Nat) (r : Nat)
  | drain (b : Nat)

open State

/-- Eleven oriented equation schemes, interpreted in both directions
by distance. The parameter r is the number of pending rounds. -/
inductive Rule : State → State → Prop
  | finish {x} : Rule (start x 0) (drain x)
  | launch {k r} : Rule (start (k+2) (r+1)) (run (k+2) (k+2) [k] r)
  | result {a b r} : Rule (run a b [] r) (start b r)
  | base {a b s r} : Rule (run a b (0::s) r) (mult a b 0 s r)
  | one {a k s r} : Rule (run a 0 ((k+1)::s) r) (run a 1 s r)
  | expand {a b k s r} :
      Rule (run a (b+1) ((k+1)::s) r) (run a b ((k+1)::k::s) r)
  | product {a c s r} : Rule (mult a 0 c s r) (run a c s r)
  | group {a b c s r} : Rule (mult a (b+1) c s r) (plus a b c a s r)
  | sum {a b c s r} : Rule (plus a b c 0 s r) (mult a b c s r)
  | unit {a b c d s r} : Rule (plus a b c (d+1) s r) (plus a b (c+1) d s r)
  | erase {b} : Rule (drain (b+1)) (drain b)

def proofLength (n : Nat) := distance Rule (start n n) (drain 0)

theorem forced : Deterministic Rule := by
  intro a b c p q
  cases p <;> cases q <;> rfl

theorem final : Terminal Rule (drain 0) := by
  intro a e
  cases e

end Rewrite

def eleventhEntry := Rewrite.proofLength tenthEntry


end
end TreeColors

/- ColorRewriteScale.lean -/
/-! A long forced derivation. The arrow operation occurs only in the
analysis of the eleven rules. -/
namespace TreeColors
noncomputable section
namespace Rewrite
open State

def Leads (x y : State) := ∃ k, Path Rule k x y

theorem prepend {x y z} (e : Rule x y) (p : Leads y z) : Leads x z := by
  obtain ⟨k,f⟩ := p
  exact ⟨_,.via e f⟩

theorem compose {x y z} (p : Leads x y) (q : Leads y z) : Leads x z := by
  obtain ⟨_,l⟩ := p
  obtain ⟨_,r⟩ := q
  exact ⟨_,chain l r⟩

theorem add (a b c d : Nat) (s r) :
    Leads (plus a b c d s r) (mult a b (c+d) s r) := by
  induction d generalizing c with
  | zero => exact ⟨1,.via .sum .stay⟩
  | succ d ih =>
    rw [show c + (d+1) = c+1 + d by omega]
    exact prepend .unit (ih _)

theorem multiply (a b c : Nat) (s r) :
    Leads (mult a b c s r) (run a (c+a*b) s r) := by
  induction b generalizing c with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨1,.via .product .stay⟩
  | succ b ih =>
    rw [Nat.mul_succ,show c+(a*b+a)=c+a+a*b by omega]
    exact prepend .group (compose (add a b c a s r) (ih _))

theorem execute (a k b : Nat) (s : List Nat) (r : Nat) :
    Leads (run a b (k::s) r) (run a (arrows a k b) s r) := by
  induction k generalizing b s with
  | zero =>
    rw [arrows]
    have p := multiply a b 0 s r
    rw [Nat.zero_add] at p
    exact prepend .base p
  | succ k ih =>
    induction b generalizing s with
    | zero => exact ⟨1,.via .one .stay⟩
    | succ b hb => exact prepend .expand (compose (hb (k::s)) (ih _ s))

theorem round {n} (h : 4 ≤ n) (r : Nat) :
    Leads (start n (r+1)) (start (PlotScale.unit n) r) := by
  have first : Rule (start n (r+1)) (run n n [n-2] r) := by
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [Nat.add_comm] at e
    subst n
    rw [Nat.add_sub_cancel]
    exact .launch
  exact prepend first (compose (execute n (n-2) n [] r) ⟨1,.via .result .stay⟩)

theorem rounds {n} (h : 4 ≤ n) (k : Nat) :
    Leads (start n k) (start (repeatOp PlotScale.unit k n) 0) := by
  induction k generalizing n with
  | zero => exact ⟨0,.stay⟩
  | succ k ih =>
    rw [Vectors.turn]
    exact compose (round h k) (ih (Nat.le_trans h (Nat.le_of_lt (PlotScale.rise h))))

theorem erase (n : Nat) : Path Rule n (drain n) (drain 0) := by
  induction n with
  | zero => exact .stay
  | succ n ih => exact .via .erase ih

theorem long {n} (h : 4 ≤ n) : repeatOp PlotScale.unit n n < proofLength n := by
  obtain ⟨k,p⟩ := rounds h n
  have e := chain p (.via .finish (erase _))
  unfold proofLength
  rw [exactDistance (R:=Rule) forced final e]
  omega

end Rewrite

theorem tenthLarge : 64 ≤ tenthEntry :=
  Nat.le_trans ninthLarge (Nat.le_of_lt tenthWins)

namespace PlotScale
theorem eleventhJump : repeatOp unit tenthEntry tenthEntry < eleventhEntry :=
  Rewrite.long (Nat.le_trans (by decide : 4 ≤ 64) tenthLarge)
end PlotScale

theorem eleventhWins : tenthEntry < eleventhEntry :=
  Nat.lt_trans (PlotScale.steps (Nat.le_trans (by decide : 4 ≤ 64) tenthLarge)
    (Nat.lt_of_lt_of_le (by decide : 0 < 64) tenthLarge)) PlotScale.eleventhJump

end
end TreeColors

/- ColorTable.lean -/
/-! A finite-model problem for relational arithmetic and recursive clauses.
A table may be partial or have many outputs for a query. In particular
we impose neither termination nor computability of the recursion. -/
namespace TreeColors
open Classical
noncomputable section
namespace Table
open Machine

structure Base (D : Type) where
  z : D
  S : D → D → Prop
  add : D → D → D → Prop
  mul : D → D → D → Prop

structure Laws {D : Type} (b : Base D) : Prop where
  nonzero : ∀ {a}, ¬b.S a b.z
  inj : ∀ {a c d}, b.S a d → b.S c d → a = c
  a0 : ∀ {a d}, b.add a b.z d → d = a
  aS : ∀ {a c e d}, b.S c e → b.add a e d → ∃ w, b.add a c w ∧ b.S w d
  m0 : ∀ {a d}, b.mul a b.z d → d = b.z
  mS : ∀ {a c e d}, b.S c e → b.mul a e d → ∃ w, b.mul a c w ∧ b.add w a d

def Num {D : Type} (b : Base D) : Nat → D → Prop
  | 0,x => x = b.z
  | i+1,x => ∃ y, Num b i y ∧ b.S y x

abbrev Facts (D : Type) := D → D → D → D → Prop

inductive Holds {D : Type} (b : Base D) (R : Facts D) : Expr → Facts D
  | lit {x y z} : Holds b R .zero x y z b.z
  | vx {x y z} : Holds b R .x x y z x
  | vy {x y z} : Holds b R .y x y z y
  | vz {x y z} : Holds b R .z x y z z
  | up {e x y z u v} : Holds b R e x y z u → b.S u v → Holds b R (.inc e) x y z v
  | down {e x y z u v} : Holds b R e x y z u →
      ((u = b.z ∧ v = b.z) ∨ b.S v u) → Holds b R (.dec e) x y z v
  | times {e f x y z u v w} : Holds b R e x y z u → Holds b R f x y z v →
      b.mul u v w → Holds b R (.mul e f) x y z w
  | yes {e f g x y z v} : Holds b R e x y z b.z → Holds b R f x y z v →
      Holds b R (.test e f g) x y z v
  | no {e f g x y z u v} : Holds b R e x y z u → u ≠ b.z → Holds b R g x y z v →
      Holds b R (.test e f g) x y z v
  | call {e f g x y z u v w s} : Holds b R e x y z u → Holds b R f x y z v →
      Holds b R g x y z w → R u v w s → Holds b R (.call e f g) x y z s

def Fixed {D : Type} (b : Base D) (p : Expr) (R : Facts D) :=
  ∀ x y z v, R x y z v ↔ Holds b R p x y z v

/-- Size m is admissible if the recursion equation and a distinguished
output fact can both hold on m points. -/
def Model (n : Nat) (p e : Expr) (m : Nat) :=
  ∃ (b : Base (Fin m)) (R : Facts (Fin m)), Laws b ∧ Fixed b p R ∧
    ∃ x y, Num b n x ∧ Holds b R e x b.z b.z y

def Score (n : Nat) (p e : Expr) (m : Nat) :=
  cost p + cost e ≤ n ∧ Model n p e m ∧ ∀ k, Model n p e k → m ≤ k

def best (n : Nat) := peak (fun m => ∃ p e, Score n p e m)

end Table

def twelfthEntry := Table.best eleventhEntry

namespace Table
open Machine
variable {D : Type} {b : Base D} {R : Facts D}

theorem nonzero (l : Laws b) {n x} (a : Num b (n+1) x) : x ≠ b.z := by
  obtain ⟨u,_,e⟩ := a
  exact fun w => l.nonzero (w ▸ e)

theorem rigid (l : Laws b) {i j : Nat} {x} (a : Num b i x) (c : Num b j x) :
    i = j := by
  induction i generalizing j x with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact False.elim (nonzero l c a)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (nonzero l a c)
    | succ j =>
      obtain ⟨u,h,s⟩ := a
      obtain ⟨v,g,t⟩ := c
      obtain rfl := l.inj s t
      exact congrArg Nat.succ (ih h g)

theorem addSound (l : Laws b) {i j : Nat} {x y z} (a : Num b i x) (c : Num b j y)
    (p : b.add x y z) : Num b (i+j) z := by
  induction j generalizing y z with
  | zero =>
    change y = b.z at c
    subst y
    rw [l.a0 p];exact a
  | succ j ih =>
    obtain ⟨v,h,s⟩ := c
    obtain ⟨w,e,t⟩ := l.aS s p
    exact ⟨w,ih h e,t⟩

theorem mulSound (l : Laws b) {i j : Nat} {x y z} (a : Num b i x) (c : Num b j y)
    (p : b.mul x y z) : Num b (i*j) z := by
  induction j generalizing y z with
  | zero =>
    change y = b.z at c
    subst y
    rw [Nat.mul_zero]
    exact l.m0 p
  | succ j ih =>
    obtain ⟨v,h,s⟩ := c
    obtain ⟨w,e,t⟩ := l.mS s p
    rw [Nat.mul_succ]
    exact addSound l (ih h e) a t

theorem decrement (l : Laws b) {n : Nat} {x y} (h : Num b n x)
    (p : (x = b.z ∧ y = b.z) ∨ b.S y x) : Num b (n-1) y := by
  cases n with
  | zero =>
    change x = b.z at h
    subst x
    exact (p.resolve_right l.nonzero).2
  | succ n =>
    have u := p.resolve_left (fun e => nonzero l h e.1)
    obtain ⟨v,w,t⟩ := h
    rw [l.inj u t]
    exact w

/-- Induction on the concrete halting derivation works even when
the table has cyclic or ambiguous entries at other arguments. -/
theorem sound {p e a c d v} (l : Laws b) (eq : Fixed b p R)
    (h : Eval p e a c d v) : ∀ {x y z w}, Num b a x → Num b c y → Num b d z →
    Holds b R e x y z w → Num b v w := by
  induction h with
  | lit => intro _ _ _ _ _ _ _ r; cases r; exact rfl
  | vx => intro _ _ _ _ u _ _ r; cases r; exact u
  | vy => intro _ _ _ _ _ u _ r; cases r; exact u
  | vz => intro _ _ _ _ _ _ u r; cases r; exact u
  | up _ ih =>
    intro _ _ _ _ a c d r
    cases r with
    | up t u => exact ⟨_,ih a c d t,u⟩
  | down _ ih =>
    intro _ _ _ _ a c d r
    cases r with
    | down t u => exact decrement l (ih a c d t) u
  | product _ _ i j =>
    intro _ _ _ _ a c d r
    cases r with
    | times q t u => exact mulSound l (i a c d q) (j a c d t) u
  | yes _ _ i j =>
    intro _ _ _ _ a c d r
    cases r with
    | yes _ u => exact j a c d u
    | no t w _ => exact False.elim (w (i a c d t))
  | no _ _ i j =>
    intro _ _ _ _ a c d r
    cases r with
    | no _ _ u => exact j a c d u
    | yes t _ => exact False.elim (nonzero l (i a c d t) rfl)
  | run _ _ _ _ i j k t =>
    intro _ _ _ _ a c d r
    cases r with
    | call u v w s =>
      exact t (i a c d u) (j a c d v) (k a c d w) ((eq ..).mp s)

theorem chainPoints {n x} (h : Num b n x) : ∀ i ≤ n, ∃ w, Num b i w := by
  induction n generalizing x with
  | zero =>
    intro i p
    have e : i = 0 := by omega
    exact ⟨x,e.symm ▸ h⟩
  | succ n ih =>
    intro i p
    rcases Nat.eq_or_lt_of_le p with u|u
    · exact ⟨x,u.symm ▸ h⟩
    obtain ⟨y,r,_⟩ := h
    exact ih r i (by omega)

theorem cardinal {m : Nat} {b : Base (Fin m)} (l : Laws b) {n x} (h : Num b n x) :
    n < m := by
  let value := fun u => if t : ∃ i, Num b i u then choose t else 0
  have sub : List.range (n+1) ⊆ List.ofFn value := by
    intro i hi
    obtain ⟨w,u⟩ := chainPoints h i (Nat.le_of_lt_succ (List.mem_range.mp hi))
    have e : ∃ i, Num b i w := ⟨i,u⟩
    apply List.mem_ofFn.mpr
    refine ⟨w,?_⟩
    unfold value
    rw [dite_eq_left e]
    exact rigid l (choose_spec e) u
  have v := List.nodup_range.length_le_of_subset sub
  rwa [List.length_range,List.length_ofFn] at v

theorem forcedSize {p e n v m} (h : Eval p e n 0 0 v) (u : Model n p e m) :
    v < m := by
  obtain ⟨b,R,l,eq,x,y,a,g⟩ := u
  exact cardinal l (sound l eq h a rfl rfl g)

end Table

end
end TreeColors

/- ColorFiniteModel.lean -/
/-! Construct actual finite models by taking the greatest fixed point
of a monotone table update on a finite carrier. -/
namespace TreeColors
noncomputable section
namespace Table
open Machine

variable {D : Type} {b : Base D} {R S : Facts D}

theorem monotone (l : ∀ a c d v, R a c d v → S a c d v) {e x y z w}
    (h : Holds b R e x y z w) : Holds b S e x y z w := by
  induction h with
  | lit => exact .lit
  | vx => exact .vx
  | vy => exact .vy
  | vz => exact .vz
  | up _ p a => exact .up a p
  | down _ p a => exact .down a p
  | times _ _ p a c => exact .times a c p
  | yes _ _ a c => exact .yes a c
  | no _ p _ a c => exact .no a p c
  | call _ _ _ p a c d => exact .call a c d (l _ _ _ _ p)

def greatest (b : Base D) (p : Expr) : Facts D :=
  fun x y z w => ∃ R : Facts D, (∀ a c d v, R a c d v → Holds b R p a c d v) ∧ R x y z w

theorem fixed (b : Base D) (p : Expr) : Fixed b p (greatest b p) := by
  have unfoldR (x y z w : D) (r : greatest b p x y z w) :
      Holds b (greatest b p) p x y z w := by
    obtain ⟨R,h,t⟩ := r
    exact monotone (S:=greatest b p) (R:=R) (fun _ _ _ _ e => ⟨R,h,e⟩) (h _ _ _ _ t)
  intro x y z w
  refine ⟨unfoldR x y z w,?_⟩
  intro h
  exact ⟨Holds b (greatest b p) p,fun _ _ _ _ t => monotone unfoldR t,h⟩

def usual (m : Nat) : Base (Fin (m+1)) where
  z := 0
  S a b := b.val = a.val+1
  add a b c := c.val = a.val + b.val
  mul a b c := c.val = a.val * b.val

theorem usualLaws (m : Nat) : Laws (usual m) := by
  constructor <;> simp only [usual,Fin.val_zero,Nat.add_zero,Nat.mul_zero]
  · intro a e;omega
  · intro a c d x y; exact Fin.ext (by omega)
  · exact fun h => Fin.ext h
  · intro a c e d p q
    refine ⟨⟨a.val+c.val,by omega⟩,rfl,?_⟩
    change d.val = a.val+c.val+1
    omega
  · exact fun h => Fin.ext h
  intro a c e d p q
  rw [p,Nat.mul_succ] at q
  exact ⟨⟨a.val*c.val,by omega⟩,rfl,q⟩

theorem usualNum {m n} (x : Fin (m+1)) (h : x.val = n) : Num (usual m) n x := by
  induction n generalizing x with
  | zero => exact Fin.ext h
  | succ n ih => exact ⟨⟨n,by omega⟩,ih _ rfl,h⟩

def Fits (m : Nat) (p e : Expr) (a b c v : Nat) :=
  ∀ x y z : Fin (m+1), x.val = a → y.val = b → z.val = c →
    ∃ u, u.val = v ∧ Holds (usual m) (greatest (usual m) p) e x y z u

theorem enough {p e a b c v} (h : Eval p e a b c v) :
    ∃ t, ∀ m ≥ t, Fits m p e a b c v := by
  induction h with
  | lit => exact ⟨0,fun _ _ _ _ _ _ _ _ => ⟨0,rfl,.lit⟩⟩
  | vx => exact ⟨0,fun _ _ x _ _ a _ _ => ⟨x,a,.vx⟩⟩
  | vy => exact ⟨0,fun _ _ _ y _ _ b _ => ⟨y,b,.vy⟩⟩
  | vz => exact ⟨0,fun _ _ _ _ z _ _ c => ⟨z,c,.vz⟩⟩
  | @up _ _ _ _ u _ ih =>
    obtain ⟨k,l⟩ := ih
    refine ⟨k+u+1,?_⟩
    intro m h x y z a b c
    obtain ⟨w,s,r⟩ := l m (by omega) x y z a b c
    exact ⟨⟨u+1,by omega⟩,rfl,.up r (congrArg Nat.succ s.symm)⟩
  | @down _ _ _ _ u _ ih =>
    obtain ⟨k,l⟩ := ih
    refine ⟨k,?_⟩
    intro m h x y z a b c
    obtain ⟨w,s,r⟩ := l m h x y z a b c
    cases u with
    | zero => exact ⟨0,rfl,.down r (.inl ⟨Fin.ext s,rfl⟩)⟩
    | succ u => exact ⟨⟨u,by omega⟩,rfl,.down r (.inr s)⟩
  | @product _ _ _ _ _ i j _ _ left right =>
    obtain ⟨k,l⟩ := left
    obtain ⟨d,e⟩ := right
    refine ⟨k+d+i*j,?_⟩
    intro m h x y z a b c
    obtain ⟨u,hu,r⟩ := l m (by omega) x y z a b c
    obtain ⟨v,hv,s⟩ := e m (by omega) x y z a b c
    exact ⟨⟨i*j,by omega⟩,rfl,.times r s (show i*j = u.val*v.val by rw [hu,hv])⟩
  | yes _ _ left right =>
    obtain ⟨k,l⟩ := left
    obtain ⟨d,e⟩ := right
    refine ⟨k+d,?_⟩
    intro m h x y z a b c
    obtain ⟨u,hu,r⟩ := l m (by omega) x y z a b c
    obtain ⟨v,hv,s⟩ := e m (by omega) x y z a b c
    have w : u = (usual m).z := Fin.ext hu
    subst u
    exact ⟨v,hv,.yes r s⟩
  | no _ _ left right =>
    obtain ⟨k,l⟩ := left
    obtain ⟨d,e⟩ := right
    refine ⟨k+d,?_⟩
    intro m h x y z a b c
    obtain ⟨u,hu,r⟩ := l m (by omega) x y z a b c
    obtain ⟨v,hv,s⟩ := e m (by omega) x y z a b c
    exact ⟨v,hv,.no r (fun w => by rw [w] at hu; cases hu) s⟩
  | run _ _ _ _ i j k t =>
    obtain ⟨b₁,h₁⟩ := i
    obtain ⟨b₂,h₂⟩ := j
    obtain ⟨b₃,h₃⟩ := k
    obtain ⟨b₄,h₄⟩ := t
    refine ⟨b₁+b₂+b₃+b₄,?_⟩
    intro m h x y z a b c
    obtain ⟨u,hu,r⟩ := h₁ m (by omega) x y z a b c
    obtain ⟨v,hv,s⟩ := h₂ m (by omega) x y z a b c
    obtain ⟨w,hw,t⟩ := h₃ m (by omega) x y z a b c
    obtain ⟨q,hq,o⟩ := h₄ m (by omega) u v w hu hv hw
    exact ⟨q,hq,.call r s t ((fixed _ _ u v w q).mpr o)⟩

theorem existsModel {p e n v} (h : Eval p e n 0 0 v) : ∃ m, Model n p e m := by
  obtain ⟨k,l⟩ := enough h
  let m := k+n
  let x : Fin (m+1) := ⟨n,by omega⟩
  obtain ⟨u,_,p⟩ := l m (by omega) x 0 0 rfl rfl rfl
  exact ⟨m+1,usual m,_,usualLaws m,fixed _ _,x,u,usualNum x rfl,p⟩

theorem bound {n : Nat} (h : 2 ≤ n) :
    Peak (fun m => ∃ p e, Score n p e m) (best n) ∧ Machine.best n < best n := by
  let pairs := (pool n).flatMap (fun p => (pool n).map (Prod.mk p))
  obtain ⟨t,u⟩ := boundOn pairs (fun s => Score n s.1 s.2)
    (fun _ _ _ a c => Nat.le_antisymm (a.2.2 _ c.2.1) (c.2.2 _ a.2.1))
  have all (i : Nat) (w : ∃ p e, Score n p e i) : i ≤ t := by
    obtain ⟨a,b,l⟩ := w
    have sz := l.1
    exact u (a,b) (List.mem_flatMap.mpr ⟨a,cover n _ (by omega),List.mem_map.mpr
      ⟨b,cover n _ (by omega),rfl⟩⟩) i l
  obtain ⟨p,e,small,w⟩ := (bestSpec h).1
  obtain ⟨m,a,g⟩ := naturalsLeast (Model n p e) (existsModel w)
  have high := hasPeak all ⟨m,p,e,small,a,g⟩
  exact ⟨high,Nat.lt_of_lt_of_le (forcedSize w a) (high.2 _ ⟨p,e,small,a,g⟩)⟩

end Table

theorem eleventhLarge : 64 ≤ eleventhEntry :=
  Nat.le_trans tenthLarge (Nat.le_of_lt eleventhWins)

namespace PlotScale

theorem twelfthJump : repeatOp unit (unit eleventhEntry) eleventhEntry < twelfthEntry :=
  Nat.lt_trans (Machine.lower eleventhLarge)
    (Table.bound (Nat.le_trans (by decide : 2 ≤ 64) eleventhLarge)).2

end PlotScale

theorem twelfthWins : eleventhEntry < twelfthEntry :=
  have h : 4 ≤ eleventhEntry := Nat.le_trans (by decide : 4 ≤ 64) eleventhLarge
  Nat.lt_trans (PlotScale.steps h (Nat.lt_trans
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) h) (PlotScale.rise h))) PlotScale.twelfthJump

end
end TreeColors

/- ColorMaximal.lean -/
/-! A maximal-family principle for families closed under unions of chains.
The proof builds the least collection closed under one chosen enlargement
and chain unions, and proves that the collection is itself a chain. -/
namespace TreeColors
open Classical
noncomputable section
namespace Maximal

abbrev Family (X : Type) := X → Prop

def Sub {X} (s t : Family X) := ∀ ⦃a⦄, s a → t a
def Chain {X} (C : Family (Family X)) :=
  ∀ ⦃s t⦄, C s → C t → Sub s t ∨ Sub t s
def union {X} (C : Family (Family X)) : Family X := fun a => ∃ s, C s ∧ s a

variable {X : Type} {s t u : Family X}

theorem refl (s : Family X) : Sub s s := fun _ => id
theorem trans (l : Sub s t) (r : Sub t u) : Sub s u := fun _ a => r (l a)
theorem antisym (l : Sub s t) (r : Sub t s) : s = t :=
  funext fun _ => propext ⟨fun a => l a,fun a => r a⟩
theorem into {C : Family (Family X)} (p : C s) : Sub s (union C) :=
  fun _ h => ⟨s,p,h⟩
theorem outside {C : Family (Family X)} (h : ∀ u, C u → Sub u s) :
    Sub (union C) s := fun _ ⟨u,p,a⟩ => h u p a

def Closed (f : Family X → Family X) (P : Family (Family X)) :=
  (∀ a, P a → P (f a)) ∧ (∀ C, Chain C → (∀ a, C a → P a) → P (union C))

def Core (f : Family X → Family X) (a : Family X) :=
  ∀ P, Closed f P → P a

variable {f : Family X → Family X}

theorem advance (h : Core f s) : Core f (f s) := fun P c => c.1 _ (h P c)
theorem combine {C : Family (Family X)} (c : Chain C) (h : ∀ a, C a → Core f a) :
    Core f (union C) := fun P p => p.2 C c (fun a u => h a u P p)

def Safe (f : Family X → Family X) (s : Family X) :=
  ∀ a, Core f a → ¬ Sub s a → Sub (f a) s

theorem separate (inc : ∀ a, Sub a (f a)) (h : Safe f s) (p : Core f t) :
    Sub t s ∨ Sub (f s) t := by
  let P := fun a => Core f a ∧ (Sub a s ∨ Sub (f s) a)
  have closed : Closed f P := by
    constructor
    · rintro a ⟨c,v|v⟩
      · refine ⟨advance c,?_⟩
        by_cases w : Sub s a
        · obtain rfl := antisym v w
          exact .inr (refl _)
        exact .inl (h a c w)
      exact ⟨advance c,.inr (trans v (inc _))⟩
    intro C c e
    refine ⟨combine c (fun a w => (e a w).1),?_⟩
    by_cases d : ∃ a, C a ∧ Sub (f s) a
    · obtain ⟨a,w,g⟩ := d
      exact .inr (trans g (into w))
    exact .inl (outside (fun a w => (e a w).2.resolve_right (fun g => d ⟨_,w,g⟩)))
  exact (p P closed).2

theorem safe (inc : ∀ a, Sub a (f a)) (h : Core f s) : Safe f s := by
  apply h (Safe f)
  constructor
  · intro a p b e l
    have bsub := (separate inc p e).resolve_right l
    by_cases w : Sub a b
    · obtain rfl := antisym bsub w
      exact refl _
    exact trans (p b e w) (inc _)
  intro C _ p a e d
  have g : ¬∀ s, C s → Sub s a := fun b => d (outside b)
  obtain ⟨s,q⟩ := Classical.not_forall.mp g
  have w : C s := Classical.byContradiction (fun d => q (fun v => False.elim (d v)))
  exact trans (p s w a e (fun j => q (fun _ => j))) (into w)

theorem maximal (P : Family (Family X))
    (closed : ∀ C, Chain C → (∀ a, C a → P a) → P (union C)) :
    ∃ s, P s ∧ ∀ t, P t → Sub s t → Sub t s := by
  let bigger := fun s t => P t ∧ Sub s t ∧ ¬ Sub t s
  let g := fun s => if h : ∃ t, bigger s t then choose h else s
  have inc (s) : Sub s (g s) := by
    unfold g
    split
    · rename_i h; exact (choose_spec h).2.1
    exact refl _
  have ok : Closed g P := by
    refine ⟨?_,closed⟩
    intro s p
    unfold g
    split
    · rename_i h; exact (choose_spec h).1
    exact p
  have chain : Chain (Core g) := by
    intro a b e h
    exact Or.symm ((separate inc (safe inc e) h).imp_right (fun l => trans (inc a) l))
  let z := union (Core g)
  have mem : Core g z := combine chain (fun _ c => c)
  have top : Sub (g z) z := into (advance mem)
  refine ⟨z,mem P ok,?_⟩
  intro t v e
  apply Classical.byContradiction
  intro no
  have l : ∃ u, bigger z u := ⟨t,v,e,no⟩
  unfold g at top
  rw [dite_eq_left l] at top
  exact (choose_spec l).2.2 top

end Maximal

end
end TreeColors

/- ColorUltra.lean -/
/-! Free ultrafilters on the natural numbers, built from finite
intersection constraints. -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Maximal

abbrev SetN := Nat → Prop
abbrev Collection := SetN → Prop
def Hit (l : List SetN) (i : Nat) := ∀ p ∈ l, p i
def From (F : Collection) (l : List SetN) := ∀ p ∈ l, F p
def Joint (F : Collection) :=
  ∀ l, From F l → ∀ k, ∃ i ≥ k, Hit l i

def both (p q : SetN) : SetN := fun i => p i ∧ q i
def opp (p : SetN) : SetN := fun i => ¬p i

structure Ultra (U : Collection) : Prop where
  wide : ∀ p, U p → ∀ n, ∃ i ≥ n, p i
  up : ∀ {p q}, U p → Sub p q → U q
  meet : ∀ {p q}, U p → U q → U (both p q)
  either : ∀ p, U p ∨ U (opp p)

variable {F U V : Collection}

theorem gather {X : Type} {C : Family (Family X)} (c : Chain C) (r : ∃ s, C s)
    (l : List X) (h : ∀ p ∈ l, union C p) : ∃ s, C s ∧ ∀ p ∈ l, s p := by
  induction l with
  | nil =>
    obtain ⟨s,b⟩ := r
    exact ⟨s,b,by simp⟩
  | cons a l ih =>
    obtain ⟨s,b,u⟩ := ih (fun _ p => h _ (List.mem_cons_of_mem _ p))
    obtain ⟨t,d,v⟩ := h _ List.mem_cons_self
    rcases c b d with w|w
    · refine ⟨t,d,?_⟩
      intro p l
      rcases List.mem_cons.mp l with rfl|e
      · exact v
      exact w (u p e)
    refine ⟨s,b,?_⟩
    intro p l
    rcases List.mem_cons.mp l with rfl|e
    · exact w v
    exact u p e

theorem fromJoin {l m : List SetN} (a : From F l) (b : From F m) : From F (l++m) :=
  fun p h => (List.mem_append.mp h).elim (a p) (b p)

theorem projectLeft {l m : List SetN} {i} (h : Hit (l++m) i) : Hit l i :=
  fun p e => h p (List.mem_append_left _ e)

theorem projectRight {l m : List SetN} {i} (h : Hit (l++m) i) : Hit m i :=
  fun p e => h p (List.mem_append_right _ e)

theorem compatible {p : SetN} (h : ∀ l, From U l → ∀ n, ∃ i ≥ n, Hit l i ∧ p i) :
    Joint (fun q => U q ∨ q = p) := by
  intro l e n
  let s := l.filter (fun q => decide (U q))
  have a : From U s := fun _ b => of_decide_eq_true (List.mem_filter.mp b).2
  obtain ⟨i,k,t,b⟩ := h s a n
  refine ⟨i,k,?_⟩
  intro q w
  rcases e q w with u|rfl
  · exact t q (List.mem_filter.mpr ⟨w,decide_eq_true u⟩)
  exact b

theorem maximalJoint (h : Joint F) :
    ∃ U, Sub F U ∧ Joint U ∧ ∀ V, Joint V → Sub U V → Sub V U := by
  let P := fun V : Collection => Joint (fun p => F p ∨ V p)
  have stable : ∀ C, Chain C → (∀ a, C a → P a) → P (union C) := by
    intro C c a l e n
    let s := l.filter (fun q => decide (¬F q))
    by_cases r : ∃ V, C V
    · have m : From (union C) s := by
        intro q w
        obtain ⟨b,t⟩ := List.mem_filter.mp w
        exact (e _ b).resolve_left (of_decide_eq_true t)
      obtain ⟨V,b,u⟩ := gather c r s m
      apply a V b l _ n
      intro q w
      by_cases v : F q
      · exact .inl v
      exact .inr (u _ (List.mem_filter.mpr ⟨w,decide_eq_true v⟩))
    apply h l _ n
    intro q w
    exact (e q w).resolve_right (fun ⟨V,b,_⟩ => r ⟨V,b⟩)
  obtain ⟨U,u,b⟩ := maximal P stable
  refine ⟨fun p => F p ∨ U p,fun _ v => .inl v,u,?_⟩
  intro V e sub p v
  have w : P V := by
    intro l z n
    exact e l (fun q r => (z q r).elim (fun t => sub (.inl t)) id) n
  exact .inr (b V w (fun _ t => sub (.inr t)) v)

theorem extend (h : Joint F) : ∃ U, Ultra U ∧ Sub F U := by
  obtain ⟨U,sub,w,mx⟩ := maximalJoint h
  have put (p : SetN) (e : ∀ l, From U l → ∀ n, ∃ i ≥ n, Hit l i ∧ p i) : U p :=
    mx _ (compatible e) (fun _ v => .inl v) (show U p ∨ p = p from .inr rfl)
  have cons {p : SetN} {l} (u : U p) (a : From U l) : From U (p::l) := by
    intro q b
    rcases List.mem_cons.mp b with rfl|r
    · exact u
    exact a q r
  refine ⟨U,⟨?_,?_,?_,?_⟩,sub⟩
  · intro p u n
    obtain ⟨i,t,b⟩ := w [p] (cons u (by simp [From])) n
    exact ⟨i,t,b _ List.mem_cons_self⟩
  · intro p q u s
    apply put
    intro l a n
    obtain ⟨i,t,b⟩ := w _ (cons u a) n
    exact ⟨i,t,fun r h => b r (List.mem_cons_of_mem _ h),s (b _ List.mem_cons_self)⟩
  · intro p q u v
    apply put
    intro l a n
    obtain ⟨i,t,b⟩ := w _ (cons u (cons v a)) n
    exact ⟨i,t,fun r h => b r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
      b _ List.mem_cons_self,b _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  intro p
  by_cases v : U (opp p)
  · exact .inr v
  left
  apply put
  intro l a n
  apply Classical.byContradiction
  intro e
  apply v
  apply put
  intro m b k
  obtain ⟨i,t,z⟩ := w _ (fromJoin a b) (n+k)
  exact ⟨i,by omega,projectRight z,fun s => e ⟨i,by omega,projectLeft z,s⟩⟩

namespace Ultra

theorem clean (u : Ultra U) {p} (a : U p) (b : U (opp p)) : False := by
  obtain ⟨_,_,e,t⟩ := u.wide _ (u.meet a b) 0
  exact t e

theorem compl (u : Ultra U) {p} (a : ¬U p) : U (opp p) := (u.either p).resolve_left a

theorem all (u : Ultra U) {p} (a : ∀ i, p i) : U p := by
  apply Classical.byContradiction
  intro b
  obtain ⟨i,_,e⟩ := u.wide _ (u.compl b) 0
  exact e (a i)

theorem tail (u : Ultra U) (n : Nat) : U (fun i => n ≤ i) := by
  apply Classical.byContradiction
  intro b
  obtain ⟨_,a,e⟩ := u.wide _ (u.compl b) n
  exact e a

theorem eq (u : Ultra U) (v : Ultra V) (a : Sub U V) : U = V := by
  funext p
  apply propext
  refine ⟨fun e => a e,fun e => ?_⟩
  apply Classical.byContradiction
  intro b
  exact v.clean e (a (u.compl b))

theorem hit (u : Ultra U) {l} (a : From U l) : U (Hit l) := by
  induction l with
  | nil => exact u.all (by simp [Hit])
  | cons p l ih =>
    have e := ih (fun q b => a q (List.mem_cons_of_mem _ b))
    apply u.up (u.meet (a p List.mem_cons_self) e)
    intro i b q t
    rcases List.mem_cons.mp t with rfl|s
    · exact b.1
    exact b.2 q s

theorem joint (u : Ultra U) : Joint U := fun _ h => u.wide _ (u.hit h)

end Ultra

end Blocks

end
end TreeColors

/- ColorEllis.lean -/
/-! A free idempotent ultrafilter for positive sums, in zero-based coordinates.
Finite intersections implement compactness of the right translations. -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Maximal

def plus (i j : Nat) := i + j + 1
def lift (V : Collection) (p : SetN) : SetN := fun i => V (fun j => p (plus i j))
def mul (U V : Collection) : Collection := fun p => U (lift V p)

variable {U V W F : Collection}

theorem prod (u : Ultra U) (v : Ultra V) : Ultra (mul U V) := by
  constructor
  · intro p b n
    obtain ⟨i,h,c⟩ := u.wide _ b n
    obtain ⟨j,_,a⟩ := v.wide _ c 0
    exact ⟨plus i j,by unfold plus; omega,a⟩
  · intro p q b e
    exact u.up b (fun _ a => v.up a (fun _ t => e t))
  · intro p q b e
    exact u.up (u.meet b e) (fun _ a => v.meet a.1 a.2)
  intro p
  rcases u.either (lift V p) with a|a
  · exact .inl a
  exact .inr (u.up a (fun _ b => v.compl b))

theorem assoc (U V W : Collection) : mul (mul U V) W = mul U (mul V W) := by
  funext p
  unfold mul lift
  apply congrArg U
  funext i
  apply congrArg V
  funext j
  apply congrArg W
  funext k
  exact congrArg p (show plus (plus i j) k = plus i (plus j k) by unfold plus; omega)

def Holds (F U : Collection) := Ultra U ∧ Sub F U
def Stable (F : Collection) :=
  (∃ U, Holds F U) ∧ ∀ U V, Holds F U → Holds F V → Sub F (mul U V)

theorem close {C : Family Collection} (c : Chain C) (h : ∀ F, C F → Stable F) :
    Stable (union C) := by
  constructor
  · apply extend
    intro l e k
    by_cases b : ∃ F, C F
    · obtain ⟨F,m,t⟩ := gather c b l e
      obtain ⟨U,u,r⟩ := (h _ m).1
      exact u.joint l (fun p b => r (t p b)) k
    refine ⟨k,Nat.le_refl _,?_⟩
    intro p q
    obtain ⟨F,u,_⟩ := e p q
    exact False.elim (b ⟨F,u⟩)
  intro U V a b p w
  obtain ⟨F,m,t⟩ := w
  exact (h _ m).2 _ _ ⟨a.1,trans (into m) a.2⟩ ⟨b.1,trans (into m) b.2⟩ t

def push (F V : Collection) : Collection := fun p => ∀ U, Holds F U → mul U V p
def pull (F V W : Collection) : Collection :=
  fun p => F p ∨ ∃ q, W q ∧ p = lift V q

theorem bundle (v : Ultra V) (w : Ultra W) {l} (h : From (pull F V W) l) :
    ∃ q, W q ∧ ∀ U, Holds F U → mul U V q → U (Hit l) := by
  induction l with
  | nil => exact ⟨fun _ => True,w.all (fun _ => trivial),fun _ u _ => u.1.all (by simp [Hit])⟩
  | cons p l ih =>
    obtain ⟨q,a,b⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have one : ∃ s, W s ∧ ∀ U, Holds F U → mul U V s → U p := by
      rcases h p List.mem_cons_self with t|⟨s,u,e⟩
      · exact ⟨fun _ => True,w.all (fun _ => trivial),fun _ r _ => r.2 t⟩
      rw [e]
      exact ⟨s,u,fun _ _ t => t⟩
    obtain ⟨s,m,r⟩ := one
    refine ⟨both s q,w.meet m a,?_⟩
    intro U u t
    have y := prod u.1 v
    have d := r _ u (y.up t (fun _ x => x.1))
    have e := b _ u (y.up t (fun _ x => x.2))
    apply u.1.up (u.1.meet d e)
    intro i j x z
    rcases List.mem_cons.mp z with rfl|g
    · exact j.1
    exact j.2 x g

theorem image (v : Ultra V) (w : Ultra W) (a : Sub (push F V) W) :
    ∃ U, Holds F U ∧ mul U V = W := by
  have h : Joint (pull F V W) := by
    intro l e n
    obtain ⟨p,b,r⟩ := bundle v w e
    have f : ∃ U, Holds F U ∧ mul U V p := by
      apply Classical.byContradiction
      intro d
      apply w.clean b
      apply a
      intro U u
      exact (prod u.1 v).compl (fun t => d ⟨U,u,t⟩)
    obtain ⟨U,u,t⟩ := f
    exact u.1.wide _ (r U u t) n
  obtain ⟨U,u,s⟩ := extend h
  exact ⟨U,⟨u,fun _ z => s (.inl z)⟩,
    (w.eq (prod u v) (fun p z => s (.inr ⟨p,z,rfl⟩))).symm⟩

theorem idempotent : ∃ U, Ultra U ∧ mul U U = U := by
  obtain ⟨F,b,mx⟩ := maximal Stable (fun _ => close)
  obtain ⟨V,v⟩ := b.1
  have a : Sub F (push F V) := fun _ t U u => b.2 U V u v t
  have ps : Stable (push F V) := by
    constructor
    · exact ⟨mul V V,prod v.1 v.1,fun _ h => h V v⟩
    intro W X w x p e
    obtain ⟨U,u,rfl⟩ := image v.1 x.1 x.2
    rw [← assoc]
    exact e _ ⟨prod w.1 u.1,b.2 W U ⟨w.1,trans a w.2⟩ u⟩
  obtain ⟨M,m,e⟩ := image v.1 v.1 (trans (mx _ ps a) v.2)
  have key (U) (u : Ultra U) :
      Sub (pull F V V) U ↔ Sub F U ∧ mul U V = V := by
    constructor
    · intro c
      exact ⟨fun _ t => c (.inl t),
        (v.1.eq (prod u v.1) (fun p z => c (.inr ⟨p,z,rfl⟩))).symm⟩
    intro c p z
    rcases z with t|⟨q,y,rfl⟩
    · exact c.1 t
    show mul U V q
    rwa [c.2]
  have ks : Stable (pull F V V) := by
    constructor
    · exact ⟨M,m.1,(key _ m.1).mpr ⟨m.2,e⟩⟩
    intro W X w x
    obtain ⟨g,d⟩ := (key _ w.1).mp w.2
    obtain ⟨j,k⟩ := (key _ x.1).mp x.2
    exact (key _ (prod w.1 x.1)).mpr
      ⟨b.2 _ _ ⟨w.1,g⟩ ⟨x.1,j⟩,by rw [assoc,k,d]⟩
  exact ⟨V,v.1,((key _ v.1).mp (trans (mx _ ks (fun _ t => .inl t)) v.2)).2⟩

end Blocks

end
end TreeColors

/- ColorSums.lean -/
/-! The finite-sums theorem for arbitrary arity. A tuple is read in
order of the supports of its disjoint blocks. Blocks may omit indices. -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Maximal
open Ramsey

variable {U : Collection}

abbrev Test := List Nat → Prop
abbrev Task := Nat × Test

def big (U : Collection) : Nat → Test → Prop
  | 0,P => P []
  | k+1,P => U (fun x => big U k (fun w => P (x::w)))

theorem fiber (u : Ultra U) (f : Rate) {d} (b : ∀ i, f i < d) :
    ∃ c < d, U (fun i => f i = c) := by
  induction d generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (b 0))
  | succ d ih =>
    by_cases h : U (fun i => f i = d)
    · exact ⟨d,Nat.lt_succ_self _,h⟩
    have a := u.compl h
    obtain ⟨j,_,s⟩ := u.wide _ a 0
    have l : f j < d := by have := b j; unfold opp at s; omega
    -- Only the large set on which f avoids d is relevant.
    let g := fun i => if f i = d then f j else f i
    have v : ∀ i, g i < d := by
      intro i
      unfold g
      have := b i
      split <;> omega
    obtain ⟨c,t,w⟩ := ih g v
    refine ⟨c,by omega,u.up (u.meet a w) ?_⟩
    intro i r
    exact (ite_eq_right (show f i ≠ d from r.1) : g i = f i).symm.trans r.2

theorem uniform (u : Ultra U) (r d : Nat) (C : Paint) (h : ∀ w, C w < d) :
    ∃ c < d, big U r (fun w => C w = c) := by
  induction r generalizing C with
  | zero => exact ⟨C [],h _,rfl⟩
  | succ r ih =>
    have k (x) := ih (fun w => C (x::w)) (fun _ => h _)
    let f := fun i => choose (k i)
    obtain ⟨c,a,e⟩ := fiber u f (fun i => (choose_spec (k i)).1)
    refine ⟨c,a,?_⟩
    rw [big]
    apply u.up e
    intro i b
    rw [← b]
    exact (choose_spec (k i)).2

def consTest (x : Nat) (P : Test) : Test := fun w => P (x::w)
def mergeTest (x : Nat) (P : Test) : Test
  | [] => False
  | y::w => P (plus x y :: w)

def branch (x : Nat) : Task → List Task
  | (0,_) => []
  | (k+1,P) => [(k,consTest x P),(k+1,mergeTest x P)]

def valid (U : Collection) (p : Task) := big U p.1 p.2
def ready (U : Collection) (l : List Task) := ∀ p ∈ l, valid U p

theorem splitLarge (u : Ultra U) (e : mul U U = U) (p : Task) (v : valid U p) :
    U (fun x => ready U (branch x p)) := by
  rcases p with ⟨_|k,P⟩
  · exact u.all (by simp [ready,branch])
  let q := fun x => big U k (consTest x P)
  have a : U q := v
  have b : mul U U q := by rw [e]; exact a
  apply u.up (u.meet a b)
  intro i t p h
  simp only [branch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact t.1
  exact t.2

def grow (l : List Task) (x : Nat) := l ++ l.flatMap (branch x)

theorem canGrow (u : Ultra U) (e : mul U U = U) (l : List Task) (v : ready U l)
    (m : Nat) : ∃ x ≥ m, ready U (grow l x) := by
  let tests := l.map (fun p x => ready U (branch x p))
  have a : From U tests := by
    intro q h
    obtain ⟨p,b,rfl⟩ := List.mem_map.mp h
    exact splitLarge u e p (v p b)
  obtain ⟨x,t,r⟩ := u.joint tests a m
  refine ⟨x,t,?_⟩
  intro p h
  rcases List.mem_append.mp h with b|b
  · exact v p b
  obtain ⟨s,j,k⟩ := List.mem_flatMap.mp b
  exact r _ (List.mem_map.mpr ⟨s,j,rfl⟩) p k

inductive Packet (f : Rate) (N : Nat) : Nat → List Nat → Prop
  | done {i} : Packet f N i []
  | fresh {i j w} : i ≤ j → j < N → Packet f N (j+1) w → Packet f N i (f j :: w)
  | merge {i j y w} : i ≤ j → j < N → Packet f N (j+1) (y::w) →
      Packet f N i (plus (f j) y :: w)

theorem serves {f : Rate} {B : Nat → List Task}
    (ok : ∀ i, ready U (B i)) (step : ∀ i, B (i+1) = grow (B i) (f i))
    {N i w} (a : Packet f N i w) :
    ∀ P, (w.length,P) ∈ B i → P w := by
  have keep {i j} (h : i ≤ j) {p} (b : p ∈ B i) : p ∈ B j := by
    induction h with
    | refl => exact b
    | @step k _ ih => rw [step k]; exact List.mem_append_left _ ih
  have child {i j} (h : i ≤ j) {p} (b : p ∈ B i) {q} (r : q ∈ branch (f j) p) :
      q ∈ B (j+1) := by
    rw [step j]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,keep h b,r⟩)
  induction a with
  | @done i =>
    intro P r
    exact ok i _ r
  | @fresh i j w h _ _ ih =>
    intro P b
    exact ih (consTest (f j) P) (child h b (by simp [branch]))
  | @merge i j y w h _ _ ih =>
    intro P b
    exact ih (mergeTest (f j) P) (child h b (by simp [branch]))

def cost (f : Rate) : Nat → Nat
  | 0 => 0
  | k+1 => cost f k + f k + 1

/-- One increasing sequence works for all finite prefixes and all
ordered choices of separated nonempty blocks within each prefix. -/
theorem infinite (r d : Nat) (C : Paint) (b : ∀ w, C w < d) :
    ∃ f, Increases f ∧ (∀ i, cost f i ≤ f i) ∧
      ∃ c, ∀ N w, Packet f N 0 w → w.length = r → C w = c := by
  obtain ⟨U,u,e⟩ := idempotent
  obtain ⟨c,_,a⟩ := uniform u r d C b
  let P : Test := fun w => C w = c
  let State := Nat × Subtype (ready U)
  let init : State := (0,⟨[(r,P)],by
    intro p h
    rw [List.mem_singleton.mp h]
    exact a⟩)
  let next := fun s : State => canGrow u e s.2.val s.2.property s.1
  let x := fun s : State => choose (next s)
  let tr : State → State := fun s : State =>
    (s.1 + x s + 1,⟨grow s.2.val (x s),(choose_spec (next s)).2⟩)
  let z : Nat → State := Nat.rec init (fun _ s => tr s)
  let f := fun i => x (z i)
  let B := fun i => (z i).2.val
  have bound (i) : cost f i ≤ f i := by
    have t : cost f i = (z i).1 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [cost,ih]
    rw [t]
    exact (choose_spec (next (z i))).1
  have inc : Increases f := by
    apply increasesOfStep
    intro i
    have h := bound (i+1)
    rw [cost] at h
    omega
  refine ⟨f,inc,bound,c,?_⟩
  intro N w l t
  apply serves (B:=B) (fun i => (z i).2.property) (fun _ => rfl) l P
  rw [t]
  exact List.mem_cons_self

end Blocks

end
end TreeColors

/- ColorPackets.lean -/
/-! A relatively large finite block sums problem. A coordinate x represents
the positive integer x+1, so the cost of all terms is the sum of their
positive representatives. -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Ramsey

def Large (n r N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ cost f (demand n r f) ≤ N ∧
    ∃ c, ∀ w, Packet f (demand n r f) 0 w → w.length = r → C w = c

def Counter (n r d N : Nat) := ∃ C, (∀ w, C w < d) ∧ ¬Large n r N C

def run (n r d : Nat) := peak (Counter n r d)

end Blocks

def thirteenthEntry := Blocks.run twelfthEntry twelfthEntry twelfthEntry

namespace Blocks
open Ramsey

def weight : List Nat → Nat
  | [] => 0
  | x::w => x+1 + weight w

theorem costMono (f : Rate) {i j} (e : i ≤ j) : cost f i ≤ cost f j := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step j _ ih => rw [cost]; omega

theorem costBase (f : Rate) (i) : i ≤ cost f i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [cost]; omega

theorem paid {f N i w} (a : Packet f N i w) (h : i ≤ N) :
    cost f i + weight w ≤ cost f N := by
  induction a with
  | done => exact costMono f h
  | @fresh i j w b e _ ih =>
    have z := ih e
    have t := costMono f b
    rw [cost] at z
    rw [weight]
    omega
  | @merge i j y w b e _ ih =>
    have z := ih e
    have t := costMono f b
    rw [cost,weight] at z
    rw [weight,plus]
    omega

theorem height {x : Nat} {w} (h : x ∈ w) : x < weight w := by
  induction w with
  | nil => cases h
  | cons y w ih =>
    rw [weight]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    have := ih e
    omega

def index (w : List Nat) := weight w - 1
def see (X : Nat → Paint) : Paint := fun w => X (index w) w

def Legal (n r d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < d) ∧ X i = clip (tuples r i) C) ∧
    ¬Large n r N (see X)

theorem menus {r : Nat} (h : 0 < r) (n d : Nat) : Menus (Legal n r d) := by
  constructor
  · intro k m x y le e p
    constructor
    · intro i l
      rw [← e i l]
      exact p.1 i (by omega)
    rintro ⟨f,a,l,c,g⟩
    apply p.2
    refine ⟨f,a,Nat.le_trans l le,c,?_⟩
    intro w t u
    have z := paid t (Nat.zero_le _)
    have s := costBase f (demand n r f)
    have pos : 0 < demand n r f := by unfold demand; omega
    have j : index w < k := by unfold index; omega
    unfold see
    rw [e _ j]
    exact g w t u
  intro i
  obtain ⟨L,b⟩ := tables (tuples r i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,c,w⟩ := p.1 i l
  rw [w]
  exact b C c

theorem project {n r d N : Nat} (p : Counter n r d N) :
    ∃ X, Legal n r d N X := by
  obtain ⟨C,b,e⟩ := p
  let X := fun i => clip (tuples r i) C
  refine ⟨X,fun _ _ => ⟨C,b,rfl⟩,?_⟩
  rintro ⟨f,a,l,c,g⟩
  apply e
  refine ⟨f,a,l,c,?_⟩
  intro w t u
  have m : w ∈ tuples r (index w) := by
    apply wordsMem (Nat.le_of_eq u)
    intro i j
    apply List.mem_range.mpr
    have := height j
    unfold index
    omega
  exact (ite_eq_left m).symm.trans (g w t u)

theorem exactRun {n r d : Nat} (h : 0 < r) (l : 0 < d) :
    Peak (Counter n r d) (run n r d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n r d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Legal n r d m X := by
      obtain ⟨m,e,p⟩ := u j
      exact ⟨m,e,project p⟩
    obtain ⟨X,p⟩ := compactPlay (menus h n d) many
    have small (w : List Nat) : see X w < d := by
      obtain ⟨C,c,e⟩ := (p (index w + 1)).1 (index w) (Nat.lt_succ_self _)
      unfold see
      rw [e]
      unfold clip
      split
      · exact c w
      exact l
    obtain ⟨f,a,_,c,g⟩ := Blocks.infinite r d (see X) small
    exact (p (cost f (demand n r f))).2 ⟨f,a,Nat.le_refl _,c,g _⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  refine ⟨0,fun _ => 0,fun _ => l,?_⟩
  rintro ⟨f,_,w,_⟩
  have s := costBase f (demand n r f)
  unfold demand at *
  omega

theorem singles {N i : Nat} {f g : Rate} (r : Nat)
    (a : Increases g) (z : i ≤ g 0) (b : g (r-1) < N) :
    Packet f N i (chunk r (f ∘ g)) := by
  induction r generalizing i g with
  | zero => exact .done
  | succ r ih =>
    have t := Nat.lt_of_le_of_lt (weak a (Nat.zero_le _)) b
    rw [chunk]
    apply Packet.fresh z t
    cases r with
    | zero => exact .done
    | succ r =>
      exact ih (g:=fun j => g (j+1)) (fun _ _ w => a (Nat.succ_lt_succ w))
        (a (Nat.lt_succ_self _)) b

theorem priorCost {f} (a : Increases f) (i : Nat) :
    i*(i+1) ≤ 2*cost f i := by
  have b (j : Nat) : j ≤ f j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.lt_of_le_of_lt ih (a (Nat.lt_succ_self _))
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have := b i
    rw [cost,Nat.succ_mul,Nat.mul_succ i (i+1)]
    omega

/-- Even if the blocks are forced to be singletons, the earlier terms
consume at least the indicated triangular number of positive units. -/
theorem fromRamsey {n r d} (h : 0 < r) (l : 0 < d) :
    Ramsey.run n r d + (n+r-1)*(n+r)/2 ≤ run n r d := by
  obtain ⟨C,b,e⟩ := (Ramsey.exactRun (n:=n) h l).1
  apply (exactRun (n:=n) h l).2
  refine ⟨C,b,?_⟩
  rintro ⟨f,a,t,c,y⟩
  apply e
  refine ⟨f,a,?_,c,fun g s v =>
    y _ (singles r s (Nat.zero_le _) v) (lengthChunk _ _)⟩
  let i := demand n r f - 1
  have w : n+r ≤ demand n r f := by unfold demand; omega
  have z : i+1 = demand n r f := by unfold i; omega
  have m := Nat.mul_le_mul (show n+r-1 ≤ i by omega) (show n+r ≤ i+1 by omega)
  have v := priorCost a i
  have j : cost f (demand n r f) = cost f i + f i + 1 := by
    conv => lhs; rw [← z,cost]
  change f i < _
  omega

end Blocks

theorem twelfthLarge : 64 ≤ twelfthEntry :=
  Nat.le_trans eleventhLarge (Nat.le_of_lt twelfthWins)

namespace PlotScale

theorem thirteenthJump : unit twelfthEntry < thirteenthEntry := by
  have h := twelfthLarge
  have p : 0 < twelfthEntry := by omega
  exact Nat.lt_of_lt_of_le (Vectors.above _ (by omega : 4 ≤ twelfthEntry))
    (Nat.le_trans (Ramsey.fromVector p (by omega : 2 ≤ twelfthEntry))
      (Nat.le_trans (Nat.le_add_right _ _) (Blocks.fromRamsey p p)))

end PlotScale

theorem thirteenthWins : twelfthEntry < thirteenthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 64) twelfthLarge))
    PlotScale.thirteenthJump

end
end TreeColors

/- ColorDuet.lean -/
/-! Simultaneous bracket matching. One tile closes a string of unmatched
brackets, then opens a string on each of two tracks. The same sequence
of tiles must empty both stacks. Words list the most recent opening first. -/
namespace TreeColors
noncomputable section
namespace Duet
open Rewrite

abbrev Word := List Nat
abbrev Port := Word × Word
abbrev Tile := Port × Port
abbrev Board := Word × Word
abbrev Game := Board × List Tile

def Fits (p : Port) (s t : Word) := ∃ z, s = p.1 ++ z ∧ t = p.2 ++ z
def Move (D : List Tile) (s t : Board) :=
  ∃ q ∈ D, Fits q.1 s.1 t.1 ∧ Fits q.2 s.2 t.2

def small (n : Nat) (w : Word) := w.length ≤ n+1 ∧ ∀ a ∈ w, a ≤ n
def Small (n : Nat) (G : Game) :=
  small n G.1.1 ∧ small n G.1.2 ∧ G.2.length ≤ 2*n+1 ∧
  ∀ q ∈ G.2, small n q.1.1 ∧ small n q.1.2 ∧ small n q.2.1 ∧ small n q.2.2

def Clears (G : Game) (k : Nat) := Path (Move G.2) k G.1 ([],[])
def First (n : Nat) (G : Game) (k : Nat) :=
  Small n G ∧ Clears G k ∧ ∀ m, Clears G m → k ≤ m
def longest (n : Nat) := peak (fun k => ∃ G, First n G k)

end Duet

def fourteenthEntry := Duet.longest thirteenthEntry

namespace Duet

def pairs {A : Type} (l : List A) := l.flatMap (fun a => l.map (Prod.mk a))
theorem pair {A : Type} {l : List A} {a b} (s : a ∈ l) (t : b ∈ l) :
    (a,b) ∈ pairs l :=
  List.mem_flatMap.mpr ⟨_,s,List.mem_map.mpr ⟨_,t,rfl⟩⟩

theorem menu (n : Nat) : ∃ L : List Game, ∀ g, Small n g → g ∈ L := by
  let W := words (List.range (n+1)) (n+1)
  let T := words (pairs (pairs W)) (2*n+1)
  have ok {w} (h : small n w) : w ∈ W :=
    wordsMem h.1 (fun _ b => List.mem_range.mpr (Nat.lt_succ_of_le (h.2 _ b)))
  refine ⟨(pairs W).flatMap (fun a => T.map (Prod.mk a)),?_⟩
  rintro ⟨⟨s,t⟩,D⟩ ⟨x,y,b,h⟩
  have u : D ∈ T := by
    apply wordsMem b
    rintro ⟨⟨a,c⟩,⟨v,w⟩⟩ z
    obtain ⟨p,q,r,g⟩ := h _ z
    exact pair (pair (ok p) (ok q)) (pair (ok r) (ok g))
  exact List.mem_flatMap.mpr ⟨_,pair (ok x) (ok y),List.mem_map.mpr ⟨_,u,rfl⟩⟩

theorem attained (n) : Peak (fun k => ∃ G, First n G k) (longest n) := by
  obtain ⟨L,b⟩ := menu n
  obtain ⟨v,e⟩ := Machine.boundOn L (First n)
    (fun _ _ _ a h => Nat.le_antisymm (a.2.2 _ h.2.1) (h.2.2 _ a.2.1))
  apply hasPeak (b:=v)
  · exact fun _ ⟨G,t⟩ => e _ (b G t.1) _ t
  exact ⟨0,(([],[]),[]),by simp [Small,small],.stay,fun _ _ => Nat.zero_le _⟩

namespace Engine

def emptyStack : Word := [0]
def ones (k : Nat) := List.replicate k 1
def pushMany (n : Nat) : Tile := (([1],[]),([],ones n))
def stop (k : Nat) : Tile := (([k+2],[]),([0],[1,0]))
def recur (k : Nat) : Tile := (([k+2],[k+2,k+1]),([1],[]))
def popOne : Tile := (([0],[0]),([1],[]))
def close : Tile := (([0],[]),([0],[]))

def tiles (n : Nat) :=
  [pushMany n,popOne,close] ++
    ((List.range (n-1)).map stop ++ (List.range (n-1)).map recur)

def config (s : Word) (b : Nat) : Board := (s++emptyStack,ones b++emptyStack)
def game (n : Nat) : Game := (config [n] n,tiles n)

theorem size {n : Nat} (h : 4 ≤ n) : Small n (game n) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [small,game,config,emptyStack]; omega
  · simp [small,game,config,emptyStack,ones]; omega
  · simp [game,tiles]; omega
  intro q m
  change q ∈ tiles n at m
  simp only [tiles,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,
    List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl|rfl)|⟨k,t,rfl⟩|⟨k,t,rfl⟩ <;>
    simp [small,pushMany,ones,close,popOne,stop,recur] <;> omega

inductive Shape (n : Nat) : Tile → Prop
  | add : Shape n (pushMany n)
  | endRec (k) : Shape n (stop k)
  | expand (k) : Shape n (recur k)
  | drain : Shape n popOne
  | finish : Shape n close

theorem shape {n q} (b : q ∈ tiles n) : Shape n q := by
  simp only [tiles,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,
    List.not_mem_nil,or_false] at b
  rcases b with (rfl|rfl|rfl)|⟨k,_,rfl⟩|⟨k,_,rfl⟩
  · exact .add
  · exact .drain
  · exact .finish
  · exact .endRec k
  exact .expand k

theorem unique {n} : Rewrite.Deterministic (Move (tiles n)) := by
  rintro a b c ⟨p,v,⟨x,e,f⟩,⟨y,g,h⟩⟩ ⟨q,w,⟨u,i,j⟩,⟨t,k,l⟩⟩
  have s := e.symm.trans i
  have r := g.symm.trans k
  have eq : p = q := by
    cases shape v <;> cases shape w <;>
      simp [pushMany,stop,recur,popOne,close] at s r ⊢ <;> simp_all
  subst q
  have := List.append_cancel_left s
  have := List.append_cancel_left r
  subst u t
  exact Prod.ext (f.trans j.symm) (h.trans l.symm)

theorem terminal (n) : Rewrite.Terminal (Move (tiles n)) ([],[]) := by
  rintro s ⟨q,v,⟨x,e,_⟩,_⟩
  cases shape v <;> cases e

end Engine

end Duet

end
end TreeColors

/- ColorBracket.lean -/
/-! A finite palette of bracket tiles with a forced, very long solution.
The value below describes stack contents during the proof only. -/
namespace TreeColors
noncomputable section
namespace Duet.Engine
open Rewrite

def q (n : Nat) : Nat → Rate
  | 0 => fun b => n + b
  | k+1 => fun b => repeatOp (q n k) b 1

def Reaches (n : Nat) (a b : Board) := ∃ m, Path (Move (tiles n)) m a b

theorem next {n a b c} (p : Move (tiles n) a b) (h : Reaches n b c) :
    Reaches n a c := by
  obtain ⟨m,t⟩ := h
  exact ⟨m+1,.via p t⟩

theorem after {n a b c} (u : Reaches n a b) (v : Reaches n b c) : Reaches n a c := by
  obtain ⟨i,p⟩ := u
  obtain ⟨j,t⟩ := v
  exact ⟨_,chain p t⟩

theorem padded (n b : Nat) : ones (n+b) ++ emptyStack = ones n ++ (ones b ++ emptyStack) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [ones,List.replicate_succ,List.cons_append] at ih ⊢
    exact congrArg (List.cons 1) ih

theorem play {n} (k) (h : k < n) (b : Nat) (s : Word) :
    Reaches n (config ((k+1)::s) b) (config s (q n k b)) := by
  induction k generalizing b s with
  | zero =>
    refine ⟨1,.via (b:=config s (q n 0 b)) ?_ .stay⟩
    exact ⟨pushMany n,by simp [tiles],⟨s++emptyStack,rfl,rfl⟩,
      ⟨ones b++emptyStack,rfl,padded n b⟩⟩
  | succ k ih =>
    induction b generalizing s with
    | zero =>
      refine ⟨1,.via (b:=config s 1) ?_ .stay⟩
      have t : k < n-1 := by omega
      exact ⟨stop k,List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨k,List.mem_range.mpr t,rfl⟩)),⟨s++emptyStack,rfl,rfl⟩,⟨[],rfl,rfl⟩⟩
    | succ b bh =>
      have t : k < n-1 := by omega
      have p : Move (tiles n) (config ((k+2)::s) (b+1)) (config ((k+2)::(k+1)::s) b) :=
        ⟨recur k,List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨k,List.mem_range.mpr t,rfl⟩)),⟨s++emptyStack,rfl,rfl⟩,
          ⟨ones b++emptyStack,by simp [config,ones,List.replicate_succ,recur],rfl⟩⟩
      exact next p (after (bh ((k+1)::s)) (ih (by omega) _ s))

theorem finish (n b : Nat) :
    Path (Move (tiles n)) (b+1) (config [] b) ([],[]) := by
  induction b with
  | zero =>
    exact .via (b:=([],[])) ⟨close,by simp [tiles],⟨[],rfl,rfl⟩,⟨[],rfl,rfl⟩⟩ .stay
  | succ b ih =>
    exact .via ⟨popOne,by simp [tiles],⟨[],rfl,rfl⟩,
      ⟨ones b++emptyStack,by simp [config,ones,List.replicate_succ,popOne],rfl⟩⟩ ih

theorem start (n b : Nat) : q n 1 b = n*b+1 := by
  induction b with
  | zero => simp [q,repeatOp]
  | succ b ih =>
    change q n 0 (q n 1 b) = _
    rw [q,ih,Nat.mul_succ]
    change n + (n*b+1) = n*b+n+1
    omega

theorem dominates (n k b : Nat) (h : 2 ≤ n) : arrows n k b ≤ q n (k+1) b := by
  induction k generalizing b with
  | zero => rw [start]; exact Nat.le_succ _
  | succ k ih =>
    induction b with
    | zero => exact Nat.le_refl _
    | succ b bh =>
      change arrows n k (arrows n (k+1) b) ≤ q n (k+1) (q n (k+2) b)
      exact Nat.le_trans (Ramsey.weak (PlotScale.vertical h k).1 bh) (ih _)

theorem lower {n : Nat} (h : 4 ≤ n) : PlotScale.unit n < longest n := by
  obtain ⟨i,p⟩ := play (n-1) (by omega : n-1 < n) n []
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at p
  have t := chain p (finish n _)
  have f : First n (game n) (i + (q n (n-1) n + 1)) :=
    ⟨size h,t,fun _ w => noShortcut (R:=Move (tiles n)) unique (terminal n) t (convert w)⟩
  have a := (attained n).2 _ ⟨game n,f⟩
  have b := dominates n (n-2) n (by omega)
  rw [show n-2+1 = n-1 by omega] at b
  unfold PlotScale.unit
  omega

end Duet.Engine

theorem thirteenthLarge : 64 ≤ thirteenthEntry :=
  Nat.le_trans twelfthLarge (Nat.le_of_lt thirteenthWins)

namespace PlotScale

theorem fourteenthJump : unit thirteenthEntry < fourteenthEntry :=
  Duet.Engine.lower (Nat.le_trans (by decide : 4 ≤ 64) thirteenthLarge)

end PlotScale

theorem fourteenthWins : thirteenthEntry < fourteenthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 64) thirteenthLarge))
    PlotScale.fourteenthJump

end
end TreeColors

/- ColorRadix.lean -/
/-! Hereditary base notation. Each fork contributes a power of the
base, plus a remainder. Equal exponents encode repeated summands. -/
namespace TreeColors
open Classical
noncomputable section
namespace Radix

inductive Term
  | zero
  | node (exponent rest : Term)
open Term

def val (b : Nat) : Term → Nat
  | zero => 0
  | node e t => b ^ val b e + val b t

def Normal (b : Nat) : Term → Prop
  | zero => True
  | node e t => Normal b e ∧ Normal b t ∧ val b (node e t) < b ^ (val b e + 1)

def notationAt (b x : Nat) : Term :=
  if a : ∃ t, Normal b t ∧ val b t = x then choose a else zero

def change (b c x : Nat) := val c (notationAt b x)

variable {b c : Nat}

theorem above (h : 2 ≤ b) (x : Nat) : x < b ^ x :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left h x)

theorem power (h : 2 ≤ b) (x : Nat) (p : 0 < x) :
    ∃ e, b^e ≤ x ∧ x < b^(e+1) := by
  have m : ∀ i : Nat, b^i ≤ x → i ≤ x := fun i z =>
    Nat.le_trans (Nat.le_of_lt (above h i)) z
  obtain ⟨l,u⟩ := hasPeak (P:=fun i : Nat => b^i ≤ x) m ⟨0,p⟩
  exact ⟨_,l,Nat.lt_of_not_ge (fun v => Nat.not_succ_le_self _ (u _ v))⟩

theorem represent (h : 2 ≤ b) (x : Nat) : ∃ t, Normal b t ∧ val b t = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases p : x = 0
    · exact ⟨zero,trivial,p.symm⟩
    obtain ⟨k,l,w⟩ := power h x (by omega)
    have t := above h k
    obtain ⟨e,a,s⟩ := ih k (by omega)
    obtain ⟨r,u,v⟩ := ih (x-b^k) (by omega)
    have f : val b (node e r) = x := by rw [val,s,v,Nat.add_sub_of_le l]
    exact ⟨node e r,⟨a,u,by rw [f,s]; exact w⟩,f⟩

theorem note (h : 2 ≤ b) (x) : Normal b (notationAt b x) ∧ val b (notationAt b x) = x := by
  unfold notationAt
  rw [dite_eq_left (represent h x)]
  exact choose_spec (represent h x)

theorem headLE (h : 2 ≤ b) {e f r s : Term} (y : Normal b (node f s))
    (v : val b (node e r) ≤ val b (node f s)) : val b e ≤ val b f := by
  have k := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) v) y.2.2
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right h).mp k)

theorem unique (h : 2 ≤ b) {t u} (x : Normal b t) (y : Normal b u)
    (e : val b t = val b u) : t = u := by
  induction t generalizing u with
  | zero =>
    cases u with
    | zero => rfl
    | node f s => have := above h (val b f); rw [val,val] at e; omega
  | node p r ip ir =>
    cases u with
    | zero => have := above h (val b p); rw [val,val] at e; omega
    | node f s =>
      have g := Nat.le_antisymm (headLE h y (Nat.le_of_eq e)) (headLE h x (Nat.le_of_eq e.symm))
      obtain rfl := ip x.1 y.1 g
      rw [val,val] at e
      exact congrArg (node p) (ir x.2.1 y.2.1 (Nat.add_left_cancel e))

structure Transfer (b c : Nat) (t : Term) : Prop where
  norm : Normal c t
  strict : ∀ u, Normal b u → val b t < val b u → val c t < val c u
  band : ∀ u, Normal b u → ∀ m, m ≤ b → val b t < m*b^(val b u) → val c t < m*c^(val c u)

theorem mulPos {a d : Nat} (h : 0 < a)  : d ≤ a*d := by
  have w := Nat.mul_le_mul_right d (show 1 ≤ a from h)
  rwa [Nat.one_mul] at w

theorem raise (h : 2 ≤ b) (l : b ≤ c) (t : Term) (a : Normal b t) :
    Transfer b c t := by
  have pos : 0 < c := by omega
  induction t with
  | zero =>
    refine ⟨trivial,?_,?_⟩
    · rintro (_|⟨p,r⟩) _ t
      · exact False.elim (Nat.lt_irrefl _ t)
      rw [val,val]
      exact Nat.lt_of_lt_of_le (Nat.pow_pos pos) (Nat.le_add_right _ _)
    intro u _ m _ x
    have g : 0 < m := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.zero_mul] at x; omega)
    exact Nat.mul_pos g (Nat.pow_pos pos)
  | node p r ip ir =>
    have xp := ip a.1
    have xr := ir a.2.1
    have low : val b r < (b-1)*b^(val b p) := by
      have s := a.2.2
      rw [val,Nat.pow_succ,Nat.mul_comm (b^val b p)] at s
      have w : (b-1+1)*b^(val b p) = b*b^(val b p) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [Nat.succ_mul] at w
      omega
    have bound := xr.band p a.1 _ (Nat.sub_le b 1) low
    have fine : val c (node p r) < b*c^val c p := by
      have w : (b-1+1)*c^val c p = b*c^val c p := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [Nat.succ_mul] at w
      rw [val]
      omega
    have top : val c (node p r) < c^(val c p + 1) := by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.lt_of_lt_of_le fine (Nat.mul_le_mul_right _ l)
    refine ⟨⟨xp.norm,xr.norm,top⟩,?_,?_⟩
    · intro u y v
      cases u with
      | zero => rw [val] at v; omega
      | node e s =>
        rcases Nat.eq_or_lt_of_le (headLE h y (Nat.le_of_lt v)) with eq|g
        · obtain rfl := unique h a.1 y.1 eq
          rw [val,val] at v ⊢
          exact Nat.add_lt_add_left (xr.strict s y.2.1 (Nat.lt_of_add_lt_add_left v)) _
        exact Nat.lt_of_lt_of_le top (Nat.le_trans
          (Nat.pow_le_pow_right pos (xp.strict e y.1 g)) (Nat.le_add_right _ _))
    intro u y m mh t
    have mm : 0 < m := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.zero_mul] at t; omega)
    have e : val b p ≤ val b u := by
      have z := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) t
      have j := Nat.lt_of_lt_of_le z (Nat.mul_le_mul_right _ mh)
      rw [Nat.mul_comm b,← Nat.pow_succ] at j
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right h).mp j)
    rcases Nat.eq_or_lt_of_le e with eq|g
    · obtain rfl := unique h a.1 y eq
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt mm)
      rw [val,Nat.succ_mul] at t ⊢
      have := xr.band p a.1 k (by omega) (by omega)
      omega
    exact Nat.lt_of_lt_of_le top (Nat.le_trans
      (Nat.pow_le_pow_right pos (xp.strict u y g)) (mulPos mm))

theorem canonical (h : 2 ≤ b) {x t} (a : Normal b t) (e : val b t = x) : notationAt b x = t :=
  unique h (note h x).1 a ((note h x).2.trans e.symm)

theorem normalOut (h : 2 ≤ b) (l : b ≤ c) (x : Nat) :
    notationAt c (change b c x) = notationAt b x :=
  canonical (Nat.le_trans h l) (raise h l _ (note h x).1).norm rfl

theorem mono (h : 2 ≤ b) (l : b ≤ c) : Increases (change b c) := by
  intro x y v
  exact (raise h l _ (note h x).1).strict _ (note h y).1 (by rw [(note h x).2,(note h y).2]; exact v)

theorem expand (h : 2 ≤ b) (l : b ≤ c) (x : Nat) : x ≤ change b c x := by
  induction x with
  | zero => exact Nat.zero_le _
  | succ x ih => exact Nat.lt_of_le_of_lt ih (mono h l (Nat.lt_succ_self x))

theorem changeZero (h : 2 ≤ b) (c : Nat) : change b c 0 = 0 := by
  unfold change
  rw [canonical h (t:=zero) (x:=0) trivial rfl]
  rfl

theorem evaluate (h : 2 ≤ b) (c e r : Nat) (l : b^e + r < b^(e+1)) :
    change b c (b^e+r) = c^(change b c e) + change b c r := by
  let p := notationAt b e
  let s := notationAt b r
  have v : val b (node p s) = b^e+r := by rw [val,(note h e).2,(note h r).2]
  have a : Normal b (node p s) :=
    ⟨(note h e).1,(note h r).1,by rw [v,(note h e).2]; exact l⟩
  unfold change
  rw [canonical h a v]
  rfl

end Radix

end
end TreeColors

/- ColorGoodstein.lean -/
/-! A growing-base countdown. The contradiction proving termination uses
embeddability of ordered binary trees, with no ordinal axioms. -/
namespace TreeColors
noncomputable section
namespace Radix

def seq (b x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => change (b+i) (b+i+1) (seq b x i) - 1

def duration (b x : Nat) := minimum (fun i => seq b x i = 0)
def run (n : Nat) := duration n (n^(n^n))

end Radix

def fifteenthEntry := Radix.run fourteenthEntry

namespace Radix
open Term Garden

def tree : Term → Plant
  | zero => .root 0 []
  | node p q => .root 1 [tree p,tree q]

theorem respect {b : Nat} (h : 2 ≤ b) {x y} (e : Fits (tree x) (tree y)) :
    val b x ≤ val b y := by
  induction y generalizing x with
  | zero =>
    cases x with
    | zero => exact Nat.le_refl _
    | node p q =>
      cases e with
      | dive a => cases a
      | meet a => omega
  | node p q ip iq =>
    rw [val]
    cases x with
    | zero => exact Nat.zero_le _
    | node f g =>
      cases e with
      | dive a m =>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at a
        rcases a with rfl|rfl
        · exact Nat.le_trans (ip m)
            (Nat.le_trans (Nat.le_of_lt (above h _)) (Nat.le_add_right _ _))
        exact Nat.le_trans (iq m) (Nat.le_add_left _ _)
      | meet _ a =>
        cases a with
        | drop r => have z := r.short; simp at z
        | keep e t =>
          cases t with
          | drop r => cases r
          | keep m _ =>
            exact Nat.add_le_add (Nat.pow_le_pow_right (by omega : 0 < b) (ip e)) (iq m)

theorem stops {b} (h : 2 ≤ b) (x) : ∃ i, seq b x i = 0 := by
  apply Classical.byContradiction
  intro d
  let z := fun i => notationAt (b+i) (seq b x i)
  have normal (i) : Normal (b+i) (z i) := (note (by omega) _).1
  have read (i) : val (b+i) (z i) = seq b x i := (note (by omega) _).2
  have fall (i) : val (b+i+1) (z (i+1)) < val (b+i+1) (z i) := by
    have r := read (i+1)
    rw [seq] at r
    have a := expand (b:=b+i) (c:=b+i+1) (by omega) (by omega) (seq b x i)
    have w : 0 < seq b x i := Nat.pos_of_ne_zero (fun v => d ⟨i,v⟩)
    change val (b+(i+1)) (z (i+1)) < change (b+i) (b+i+1) (seq b x i)
    rw [r]
    omega
  obtain ⟨i,j,t,u⟩ := kruskal (fun k => tree (z k))
  have lower (k) (l : i < k) : val (b+k) (z k) < val (b+k) (z i) := by
    induction l with
    | refl => exact fall i
    | @step k r ih =>
      have bound : i < k := r
      have v := (raise (b:=b+k) (c:=b+k+1) (by omega) (by omega) _ (normal k)).strict
        _ (raise (b:=b+i) (c:=b+k) (by omega) (by omega) _ (normal i)).norm ih
      exact Nat.lt_trans (fall k) v
  exact Nat.not_lt_of_le (respect (by omega : 2 ≤ b+j) u) (lower j t)

theorem ended {b} (h : 2 ≤ b) (x) : seq b x (duration b x) = 0 :=
  (minimumSpec (stops h x)).1

end Radix

end
end TreeColors

/- ColorCarries.lean -/
/-! Carrying cannot decrease the value after a strict base increase.
In particular, different summands can pay for different parts of the descent. -/
namespace TreeColors
noncomputable section
namespace Radix

variable {b c : Nat}

theorem onPower (h : 2 ≤ b) (c e : Nat) :
    change b c (b^e) = c^(change b c e) := by
  have u := evaluate h c e 0 (by
    rw [Nat.add_zero]; exact Nat.pow_lt_pow_right h (Nat.lt_succ_self _))
  rw [Nat.add_zero,changeZero h,Nat.add_zero] at u
  exact u

theorem below (h : 2 ≤ b) (l : b ≤ c) {n k} (s : n < b^(k+1)) :
    change b c n < b*c^(change b c k) := by
  apply (raise h l _ (note h n).1).band _ (note h k).1 _ (Nat.le_refl _)
  rw [(note h n).2,(note h k).2,Nat.mul_comm,← Nat.pow_succ]
  exact s

theorem insertPower (h : 2 ≤ b) (l : b < c) (x e : Nat) :
    change b c x + c^(change b c e) ≤ change b c (x + b^e) := by
  have o := Nat.le_of_lt l
  have m := mono h o
  have pos : 0 < c := by omega
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases t : x < b^e
    · have u : b^e + x < b^(e+1) := by
        have a := Nat.mul_le_mul_left (b^e) h
        rw [Nat.pow_succ]
        omega
      rw [Nat.add_comm x,evaluate h _ _ _ u,Nat.add_comm]
      exact Nat.le_refl _
    obtain ⟨k,p,w⟩ := power h x (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < b))
      (Nat.le_of_not_lt t))
    have le : e ≤ k :=
      Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right h).mp
        (Nat.lt_of_le_of_lt (Nat.le_of_not_lt t) w))
    by_cases v : x + b^e < b^(k+1)
    · have y := above h k
      let r := x-b^k
      have a : b^k + r = x := Nat.add_sub_of_le p
      have d := ih r (by unfold r; omega)
      have z := evaluate h c k (r+b^e) (by rw [← Nat.add_assoc,a]; exact v)
      rw [← Nat.add_assoc,a] at z
      have q := evaluate h c k r (by rw [a]; exact w)
      rw [a] at q
      rw [q,z,Nat.add_assoc]
      exact Nat.add_le_add_left d _
    have a := below h o w
    have d : c^(change b c e) ≤ c^(change b c k) :=
      Nat.pow_le_pow_right pos (Ramsey.weak m le)
    have j : (b+1)*c^(change b c k) ≤ c^(change b c (k+1)) := by
      have f := Nat.mul_le_mul_right (c^(change b c k)) l
      apply Nat.le_trans f
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right pos (m (Nat.lt_succ_self _))
    rw [Nat.succ_mul] at j
    have g := Ramsey.weak m (Nat.le_of_not_lt v)
    rw [onPower h] at g
    omega

theorem superadd (h : 2 ≤ b) (l : b < c) (x y : Nat) :
    change b c x + change b c y ≤ change b c (x+y) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases a : y = 0
    · rw [a,changeZero h,Nat.add_zero,Nat.add_zero]; exact Nat.le_refl _
    obtain ⟨k,p,w⟩ := power h y (by omega)
    have t := above h k
    let r := y - b^k
    have g : b^k + r = y := Nat.add_sub_of_le p
    have o := evaluate h c k r (by rw [g]; exact w)
    rw [g] at o
    have d := insertPower h l (x+r) k
    rw [Nat.add_assoc,Nat.add_comm r,g] at d
    have s := ih r (by unfold r; omega)
    omega

theorem many (h : 2 ≤ b) (l : b < c) (m y : Nat) :
    m * change b c y ≤ change b c (m*y) := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (superadd h l _ _)

theorem onBase (h : 2 ≤ b) (c) : change b c b = c := by
  have z : change b c 1 = 1 := by
    have := onPower h c 0
    rwa [Nat.pow_zero,changeZero h,Nat.pow_zero] at this
  have a := onPower h c 1
  rwa [Nat.pow_one,z,Nat.pow_one] at a

end Radix

end
end TreeColors

/- ColorReserve.lean -/
/-! Lower bounds on the base reached before a prescribed reserve is
exhausted. A reserve is a function of the current base. -/
namespace TreeColors
noncomputable section
namespace Radix
open Vectors PlotScale

def Track (n : Nat) (V : Rate) :=
  ∀ b, n ≤ b → V (b+1) = change b (b+1) (V b) - 1
def Save (P : Rate) := ∀ b, 2 ≤ b → P (b+1) ≤ change b (b+1) (P b)

def Buys (n low shift : Nat) (V R g : Rate) :=
  ∀ P, Save P → ∀ b, n ≤ b → ∀ x, low ≤ x → x+shift ≤ b →
    P b + R b ≤ V b → ∃ c ≥ b, g x + shift ≤ c ∧ P c ≤ V c

variable {n : Nat} {V P Q : Rate}

theorem add (p : Save P) (q : Save Q) : Save (fun b => P b + Q b) := by
  intro b h
  exact Nat.le_trans (Nat.add_le_add (p b h) (q b h)) (superadd h (Nat.lt_succ_self b) _ _)

theorem copies (p : Save P) (i) : Save (fun b => i*P b) := by
  intro b h
  exact Nat.le_trans (Nat.mul_le_mul_left _ (p b h)) (many h (Nat.lt_succ_self b) _ _)

theorem const (i) : Save (fun _ => i) :=
  fun b h => expand h (Nat.le_succ b) _

theorem pow (p : Save P) : Save (fun b => b^(P b)) := by
  intro b h
  rw [onPower h]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (p b h)

theorem several {g R : Rate} {a s : Nat}
    (u : Buys n a s V R g) (z : Save R) (up : ∀ x, a ≤ x → x ≤ g x)
    (p : Save P) (i b : Nat) (h : n ≤ b) (x : Nat) (v : a ≤ x) (w : x+s ≤ b)
    (r : P b + i * R b ≤ V b) :
    ∃ c ≥ b, repeatOp g i x + s ≤ c ∧ P c ≤ V c := by
  induction i generalizing b x with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at r
    exact ⟨b,Nat.le_refl _,w,r⟩
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at r
    obtain ⟨t,j,l,m⟩ := u _ (add p (copies z i)) _ h x v w r
    obtain ⟨c,d,e,f⟩ := ih t (Nat.le_trans h j) (g x) (Nat.le_trans v (up _ v)) l m
    rw [turn]
    exact ⟨c,Nat.le_trans j d,e,f⟩

theorem tick (w : Track n V) (p : Save P) {b x}
    (h : n ≤ b) (a : 2 ≤ b) (pos : 0 < x) (r : P b + x ≤ V b) :
    P (b+1) + (change b (b+1) x - 1) ≤ V (b+1) := by
  have u : change b (b+1) (P b) + change b (b+1) x ≤ change b (b+1) (V b) :=
    Nat.le_trans (superadd a (Nat.lt_succ_self b) _ _)
      (Ramsey.weak (mono a (Nat.le_succ _)) r)
  have z := p _ a
  have t : x ≤ change b (b+1) x := expand a (Nat.le_succ b) x
  rw [w b h]
  omega

theorem buysPow (h : 2 ≤ n) (w : Track n V) (k : Nat) :
    Buys n 0 1 V (fun b => b^k) (finish k) := by
  induction k with
  | zero =>
    intro P p b a x _ r m
    obtain t := tick w p a (Nat.le_trans h a) (Nat.pow_pos (by omega : 0 < b)) m
    exact ⟨b+1,by omega,by change x+1+1 ≤ b+1; omega,Nat.le_trans (Nat.le_add_right ..) t⟩
  | succ k ih =>
    intro P p b a x u r m
    have g : 2 ≤ b := by omega
    have t := tick w p a g (Nat.pow_pos (by omega : 0 < b)) m
    rw [onPower g] at t
    have q : k+1 ≤ change b (b+1) (k+1) := expand g (Nat.le_succ b) _
    have d : (b+1)^(k+1) ≤ (b+1)^change b (b+1) (k+1) := Nat.pow_le_pow_right (Nat.succ_pos b) q
    rw [Nat.pow_succ,Nat.mul_comm,Nat.succ_mul] at d
    have y := Nat.mul_le_mul_right ((b+1)^k) r
    have z : 0 < (b+1)^k := Nat.pow_pos (Nat.succ_pos b)
    obtain ⟨c,l,e,f⟩ := several ih (pow (const k)) (fun i _ => Nat.le_of_lt (further k i))
      p (x+1) (b+1) (by omega) x u (by omega)
      (by change P (b+1)+(x+1)*(b+1)^k ≤ _; omega)
    exact ⟨c,by omega,e,f⟩

theorem oneBig (w : Track n V) (p : Save P) {b : Nat} (l : 4 ≤ n) (a : n ≤ b)
    (m : P b + b^b ≤ V b) :
    ∃ c ≥ b, unit b + b < c ∧ P c ≤ V c := by
  have g : 2 ≤ b := by omega
  have t := tick w p a g (Nat.pow_pos (by omega : 0 < b)) m
  rw [onPower g,onBase g] at t
  have f : (b+1)^b < (b+1)^(b+1) := Nat.pow_lt_pow_right (by omega : 1 < b+1) (Nat.lt_succ_self b)
  obtain ⟨c,e,u,v⟩ := buysPow (by omega) w b P p (b+1) (by omega)
    b (Nat.zero_le _) (Nat.le_refl _) (by change P (b+1)+(b+1)^b ≤ _; omega)
  let r := b-3
  let j := repeatOp (finish (0+r+2)) b b
  have i : arrows b (r+1) b ≤ j :=
    compareRepeats (grows (0+r)) (scale (by omega : 4 ≤ b) r 0)
      (by omega : 1 ≤ b) (Nat.le_refl b) b
  have base : b ≤ j := longer (grows (0+r)) b (Nat.zero_le b)
  have d : j+j+1 ≤ finish (0+r+3) b := by
    rw [finish]
    exact double (0+r+1) j
  rw [show 0+r+3=b by unfold r; omega] at d
  rw [show r+1=b-2 by unfold r; omega] at i
  exact ⟨c,by omega,by unfold unit; omega,v⟩

def towerStep (t : Nat) := repeatOp unit t t
def window (n : Nat) := repeatOp towerStep n n

theorem baseSave : Save id := fun b h => Nat.le_of_eq (onBase h (b+1)).symm

theorem bigSave : Save (fun b => b*b^b) := by
  intro b h
  have a := pow (add baseSave (const 1)) b h
  change (b+1)^(b+1+1) ≤ change b (b+1) (b^(b+1)) at a
  rw [Nat.pow_succ,Nat.pow_succ b b, Nat.mul_comm ((b+1)^(b+1)),Nat.mul_comm (b^b)] at a
  exact a

theorem paysUnit (w : Track n V) (h : 4 ≤ n) : Buys n 4 0 V (fun b => b^b) unit := by
  intro P p b a x z s r
  obtain ⟨c,m,v,l⟩ := oneBig w p h a r
  have t := monotone z (show x ≤ b by omega)
  exact ⟨c,m,by omega,l⟩

theorem paysGroup (w : Track n V) (h : 4 ≤ n) :
    Buys n 4 0 V (fun b => b*b^b) towerStep := by
  intro P p b a x z s r
  have d := Nat.mul_le_mul_right (b^b) (show x ≤ b by omega)
  exact several (paysUnit w h) (pow baseSave) (fun i g => Nat.le_of_lt (rise g)) p x b a x z s
    (Nat.le_trans (Nat.add_le_add_left d _) r)

theorem enough {n} (h : 4 ≤ n) :
    1 + n^n + (n+1)*(n*n^n) ≤ n^(n^n) := by
  have g := Nat.pow_le_pow_right (show 0 < n by omega) (show 2 ≤ n by omega)
  rw [Nat.pow_two] at g
  have d := Nat.mul_le_mul_right n h
  have m : (n+1)+2 ≤ n^n := by omega
  have e := Nat.pow_le_pow_right (show 0 < n by omega) m
  rw [Nat.pow_add,Nat.pow_two,Nat.pow_succ,Nat.mul_comm (n^n),Nat.mul_comm (n*n^n)] at e
  have u : n+1+1 ≤ n*n := by omega
  have v := Nat.mul_le_mul_right (n*n^n) u
  have c := Nat.mul_le_mul_right (n^n) h
  have a : 0 < n^n := Nat.pow_pos (by omega)
  rw [Nat.succ_mul] at v
  omega

end Radix

end
end TreeColors

/- ColorRadixScale.lean -/
namespace TreeColors
noncomputable section
namespace Radix
open PlotScale

theorem before {n x k : Nat} (h : 2 ≤ n) (a : 0 < seq n x k) :
    k < duration n x := by
  apply Nat.lt_of_not_ge
  intro t
  have z : seq n x k = 0 := by
    clear a
    induction t with
    | refl => exact ended h _
    | @step k _ ih =>
      rw [seq,ih,changeZero (by omega : 2 ≤ n+k)]
  omega

theorem whole {n} (h : 4 ≤ n) : n ≤ window n := by
  have g (i) : n ≤ repeatOp towerStep i n := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [repeatOp]
      exact Nat.le_trans ih (Nat.le_of_lt (steps (by omega) (by omega : 0 < repeatOp towerStep i n)))
  exact g n

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (window n) n < run n := by
  let x := n^(n^n)
  let V := fun b => seq n x (b-n)
  have w : Track n V := by
    intro b r
    unfold V
    rw [show b+1-n=b-n+1 by omega,seq,Nat.add_sub_of_le r]
  have a : 1 + n^n + (n+1)*(n*n^n) ≤ V n := by
    unfold V
    rw [Nat.sub_self]
    exact enough h
  obtain ⟨t,u,g,m⟩ := several (paysGroup w h) bigSave
    (fun i z => Nat.le_of_lt (steps z (by omega : 0 < i)))
    (add (const 1) (pow baseSave)) (n+1) n (Nat.le_refl n) n h (Nat.le_refl _) a
  change 1+t^t ≤ V t at m
  change repeatOp unit (window n) (window n) ≤ t at g
  have r := Nat.le_trans (iterMono h (whole h) (window n)) g
  obtain ⟨c,_,s,v⟩ := oneBig w (const 1) h u m
  have y : t < unit t := rise (by omega)
  have a := before (by omega : 2 ≤ n) (show 0 < seq n x (c-n) from v)
  change _ < duration n x
  omega

end Radix

theorem fourteenthLarge : 64 ≤ fourteenthEntry :=
  Nat.le_trans thirteenthLarge (Nat.le_of_lt fourteenthWins)

namespace PlotScale

theorem fifteenthJump : repeatOp unit (Radix.window fourteenthEntry) fourteenthEntry < fifteenthEntry :=
  Radix.lower (Nat.le_trans (by decide : 4 ≤ 64) fourteenthLarge)

end PlotScale

theorem fifteenthWins : fourteenthEntry < fifteenthEntry := by
  have h : 4 ≤ fourteenthEntry := Nat.le_trans (by decide : 4 ≤ 64) fourteenthLarge
  exact Nat.lt_trans (PlotScale.steps h (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) h) (Radix.whole h))) PlotScale.fifteenthJump

end
end TreeColors

/- ColorCalculus.lean -/
/-! An iterator calculus. Reduction may take place in either child,
including arguments the outer function will discard. -/
namespace TreeColors
noncomputable section
namespace Calculus

inductive Ty
  | nat
  | fn (a b : Ty)

inductive Code
  | zero | inc | K | S | iter
  | app (f x : Code)

open Ty Code
local infixr:30 " ⇒ₜ " => Ty.fn
local infixl:68 " ⬝ " => Code.app

inductive Typed : Code → Ty → Prop
  | z : Typed zero nat
  | s : Typed inc (nat ⇒ₜ nat)
  | k {a b} : Typed K (a ⇒ₜ b ⇒ₜ a)
  | sub {a b c} : Typed S ((a ⇒ₜ b ⇒ₜ c) ⇒ₜ (a ⇒ₜ b) ⇒ₜ a ⇒ₜ c)
  | it {a} : Typed iter (a ⇒ₜ (a ⇒ₜ a) ⇒ₜ nat ⇒ₜ a)
  | ap {f x a b} : Typed f (a ⇒ₜ b) → Typed x a → Typed (f ⬝ x) b

inductive Step : Code → Code → Prop
  | drop {a b} : Step a (K ⬝ a ⬝ b)
  | dist {a b c} : Step (a ⬝ c ⬝ (b ⬝ c)) (S ⬝ a ⬝ b ⬝ c)
  | stop {z f} : Step z (iter ⬝ z ⬝ f ⬝ zero)
  | more {z f x} : Step (f ⬝ (iter ⬝ z ⬝ f ⬝ x)) (iter ⬝ z ⬝ f ⬝ (inc ⬝ x))
  | left {a b c} : Step a b → Step (a ⬝ c) (b ⬝ c)
  | right {a b c} : Step a b → Step (c ⬝ a) (c ⬝ b)

def size : Code → Nat
  | .app a b => size a + size b + 1
  | _ => 1

def numeral : Nat → Code
  | 0 => zero
  | n+1 => inc ⬝ numeral n

def Forward (a b : Code) := Step b a

def Lasts (n k : Nat) :=
  ∃ f y, size f ≤ n ∧ Typed f (nat ⇒ₜ nat) ∧
    Rewrite.Path Forward k (f ⬝ numeral n) y

def run (n : Nat) := peak (Lasts n)

end Calculus

def sixteenthEntry := Calculus.run fifteenthEntry

namespace Calculus
open Ty Code
local infixr:30 " ⇒ₜ " => Ty.fn
local infixl:68 " ⬝ " => Code.app

inductive Down : Code → Code → Prop
  | step {a b} : Step a b → Down a b
  | peel {a} : Down a (inc ⬝ a)

def Red : Ty → Code → Prop
  | nat,t => Acc Down t
  | a ⇒ₜ b,t => ∀ x, Red a x → Red b (t ⬝ x)

def Neutral (t : Code) :=
  (∀ x, t ≠ inc ⬝ x) ∧ t ≠ inc ∧
  (∀ x, t ≠ K ⬝ x) ∧ (∀ x y, t ≠ S ⬝ x ⬝ y) ∧
  (∀ x y, t ≠ iter ⬝ x ⬝ y) ∧ t ≠ K ∧ t ≠ S ∧ t ≠ iter ∧
  (∀ x, t ≠ S ⬝ x) ∧ (∀ x, t ≠ iter ⬝ x)

variable {a b c : Ty} {t x y z : Code}

theorem closed (e : Step x y) (r : Red a y) : Red a x := by
  induction a generalizing x y with
  | nat => exact (show Acc Down y from r).inv (Down.step e)
  | fn a b _ ih => exact fun t s => ih (Step.left e) (r _ s)

theorem smaller (h : Acc Down x) : Acc Step x := by
  induction h with
  | intro x _ ih => exact .intro _ (fun _ e => ih _ (.step e))

theorem leftChild {x y} (h : Acc Step (x ⬝ y)) : Acc Step x := by
  generalize eq : x ⬝ y = t at h
  induction h generalizing x with
  | intro t _ ih =>
    subst t
    exact .intro _ (fun p e => ih _ (.left e) rfl)

theorem applied (h : Neutral t) (x) : Neutral (t ⬝ x) := by
  obtain ⟨_,p,_,_,_,q,r,s,u,v⟩ := h
  simp [Neutral,p,q,r,s,u,v]

theorem saturated (a : Ty) :
    (∀ t, Red a t → Acc Step t) ∧
    (∀ t, Neutral t → (∀ x, Step x t → Red a x) → Red a t) := by
  induction a with
  | nat =>
    refine ⟨fun _ h => smaller h,?_⟩
    intro t h f
    apply Acc.intro
    intro x p
    cases p with
    | step e => exact f _ e
    | peel => exact False.elim (h.1 _ rfl)
  | fn a b ia ib =>
    constructor
    · intro t r
      exact leftChild (ib.1 _ (r _ (ia.2 zero (by simp [Neutral]) (fun _ e => by cases e))))
    intro t h f u r
    have z := ia.1 u r
    induction z with
    | intro u _ ih =>
      apply ib.2 _ (applied h u)
      intro v p
      cases p with
      | drop => exact False.elim (h.2.2.1 _ rfl)
      | dist => exact False.elim (h.2.2.2.1 _ _ rfl)
      | stop | more => exact False.elim (h.2.2.2.2.1 _ _ rfl)
      | left e => exact f _ e _ r
      | right e => exact ih _ e (closed e r)

theorem sn (r : Red a t) : Acc Step t := (saturated a).1 _ r
theorem sat (h : Neutral t) (f : ∀ x, Step x t → Red a x) : Red a t :=
  (saturated a).2 _ h f

theorem successor (p : Acc Down t) : Acc Down (inc ⬝ t) := by
  induction p with
  | intro t u ih =>
    constructor
    intro x h
    cases h with
    | peel => exact .intro _ u
    | step e =>
      cases e with
      | left e => cases e
      | right e => exact ih _ (.step e)

theorem constant (rx : Red a x) (ry : Red b y) : Red a (K ⬝ x ⬝ y) := by
  induction sn rx generalizing y with
  | intro x _ ix =>
    induction sn ry with
    | intro y _ iy =>
      apply sat (by simp [Neutral])
      intro u p
      cases p with
      | drop => exact rx
      | left e =>
        cases e with
        | left e => cases e
        | right e => exact ix _ e (closed e rx) ry
      | right e => exact iy _ e (closed e ry)

theorem substitute (rx : Red (a ⇒ₜ b ⇒ₜ c) x) (ry : Red (a ⇒ₜ b) y)
    (rz : Red a z) : Red c (S ⬝ x ⬝ y ⬝ z) := by
  induction sn rx generalizing y z with
  | intro x _ ix =>
    induction sn ry generalizing z with
    | intro y _ iy =>
      induction sn rz with
      | intro z _ iz =>
        apply sat (by simp [Neutral])
        intro t p
        cases p with
        | dist => exact rx _ rz _ (ry _ rz)
        | left e =>
          cases e with
          | left e =>
            cases e with
            | left e => cases e
            | right e => exact ix _ e (closed e rx) ry rz
          | right e => exact iy _ e (closed e ry) rz
        | right e => exact iz _ e (closed e rz)

theorem looping (rx : Red a x) (ry : Red (a ⇒ₜ a) y)
    (rz : Acc Down z) : Red a (iter ⬝ x ⬝ y ⬝ z) := by
  induction sn rx generalizing y z with
  | intro x _ ix =>
    induction sn ry generalizing z with
    | intro y _ iy =>
      induction rz with
      | intro z prev iz =>
        apply sat (by simp [Neutral])
        intro t p
        cases p with
        | stop => exact rx
        | more => exact ry _ (iz _ .peel)
        | left e =>
          cases e with
          | left e =>
            cases e with
            | left e => cases e
            | right e => exact ix _ e (closed e rx) ry (.intro _ prev)
          | right e => exact iy _ e (closed e ry) (.intro _ prev)
        | right e => exact iz _ (.step e)

theorem reducible (p : Typed t a) : Red a t := by
  induction p with
  | z => exact sat (by simp [Neutral]) (fun _ e => by cases e)
  | s => exact fun _ h => successor h
  | k => exact fun _ u _ v => constant u v
  | sub => exact fun _ u _ v _ w => substitute u v w
  | it => exact fun _ u _ v _ w => looping u v w
  | ap _ _ i j => exact i _ j

theorem strong (p : Typed t a) : Acc Step t := sn (reducible p)

end Calculus

end
end TreeColors

/- ColorNormalize.lean -/
/-! Finite branching turns normalization into a numerical bound. -/
namespace TreeColors
noncomputable section
namespace Calculus
open Ty Code Rewrite
local infixr:30 " ⇒ₜ " => Ty.fn
local infixl:68 " ⬝ " => Code.app

def alphabet := [zero,inc,K,S,iter]
def pool : Nat → List Code
  | 0 => []
  | n+1 => alphabet ++ (pool n).flatMap (fun x => (pool n).map (app x))

theorem positive (f) : 0 < size f := by cases f <;> simp [size]

theorem cover {n f} (h : size f ≤ n) : f ∈ pool n := by
  induction n generalizing f with
  | zero => exact False.elim (Nat.not_le_of_lt (positive f) h)
  | succ n ih =>
    rw [pool]
    cases f with
    | app x y =>
      rw [size] at h
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,ih (by omega),
        List.mem_map.mpr ⟨y,ih (by omega),rfl⟩⟩)
    | _ => simp [alphabet]

theorem localBound {x y} (s : Step x y) : size x ≤ 2*size y := by
  induction s <;> simp only [size] <;> omega

theorem finiteMax {A : Type} (l : List A) (P : A → Nat → Prop)
    (h : ∀ x ∈ l, ∃ b, ∀ i, P x i → i ≤ b) :
    ∃ b, ∀ x ∈ l, ∀ i, P x i → i ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨u,m⟩ := h a List.mem_cons_self
    obtain ⟨v,k⟩ := ih (fun x e => h x (List.mem_cons_of_mem _ e))
    refine ⟨u+v,?_⟩
    intro x b i z
    rcases List.mem_cons.mp b with rfl|t
    · exact Nat.le_trans (m i z) (Nat.le_add_right _ _)
    exact Nat.le_trans (k x t i z) (Nat.le_add_left _ _)

theorem bound {x} (h : Acc Step x) : ∃ b, ∀ k y, Path Forward k x y → k ≤ b := by
  induction h with
  | intro x _ ih =>
    let P := fun t k => Step t x ∧ ∃ y, Path Forward k t y
    have a : ∀ t ∈ pool (2*size x), ∃ b, ∀ i, P t i → i ≤ b := by
      intro t _
      by_cases e : Step t x
      · obtain ⟨b,w⟩ := ih _ e
        exact ⟨b,fun i ⟨_,_,p⟩ => w i _ p⟩
      exact ⟨0,fun _ z => False.elim (e z.1)⟩
    obtain ⟨b,g⟩ := finiteMax _ P a
    refine ⟨b+1,?_⟩
    intro k y t
    cases t with
    | stay => exact Nat.zero_le _
    | via e p => exact Nat.succ_le_succ (g _ (cover (localBound e)) _ ⟨e,_,p⟩)

theorem num (n) : Typed (numeral n) nat := by
  induction n with
  | zero => exact .z
  | succ n ih => exact .ap .s ih

theorem attained {n} (h : 1 ≤ n) : Peak (Lasts n) (run n) := by
  let P := fun f k => Typed f (nat ⇒ₜ nat) ∧ ∃ y, Path Forward k (f ⬝ numeral n) y
  have a : ∀ f ∈ pool n, ∃ b, ∀ i, P f i → i ≤ b := by
    intro f _
    by_cases t : Typed f (nat ⇒ₜ nat)
    · obtain ⟨b,v⟩ := bound (strong (t.ap (num n)))
      exact ⟨b,fun i ⟨_,_,p⟩ => v i _ p⟩
    exact ⟨0,fun i z => False.elim (t z.1)⟩
  obtain ⟨b,g⟩ := finiteMax _ P a
  exact hasPeak (b:=b) (fun k ⟨f,y,s,t,p⟩ => g f (cover s) k ⟨t,y,p⟩) ⟨0,inc,_,h,.s,.stay⟩

end Calculus

end
end TreeColors

/- ColorRealize.lean -/
/-! The program proof uses an interpretation by actual functions. At
base type the meaning of a term requires a finite path to its numeral. -/
namespace TreeColors
noncomputable section
namespace Calculus
open Ty Code Rewrite
local infixr:30 " ⇒ₜ " => Ty.fn
local infixl:68 " ⬝ " => Code.app

def Leads (x y : Code) := ∃ k, Path Forward k x y

variable {p q r t u v : Code}

theorem inLeft {k} (h : Path Forward k p q) (t) :
    Path Forward k (p ⬝ t) (q ⬝ t) := by
  induction h with
  | stay => exact .stay
  | via e _ ih => exact .via (Step.left e) ih

theorem inRight {k} (t) (h : Path Forward k p q) :
    Path Forward k (t ⬝ p) (t ⬝ q) := by
  induction h with
  | stay => exact .stay
  | via e _ ih => exact .via (Step.right e) ih

theorem Leads.trans (h : Leads p q) (e : Leads q r) : Leads p r := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := e
  exact ⟨_,chain a b⟩

theorem once (h : Step q p) : Leads p q := ⟨1,.via h .stay⟩

def Den : Ty → Type
  | nat => Nat
  | fn a b => Den a → Den b

def Real : (a : Ty) → Code → Den a → Prop
  | nat,t,x => Leads t (numeral x)
  | fn a b,t,f => ∀ u x, Real a u x → Real b (t ⬝ u) (f x)

variable {a b c : Ty}

theorem expand {x : Den a} (h : Leads p q) (e : Real a q x) : Real a p x := by
  induction a generalizing p q with
  | nat => exact h.trans e
  | fn a b _ ih =>
    obtain ⟨_,w⟩ := h
    exact fun u y z => ih ⟨_,inLeft w u⟩ (e u y z)

structure Works (a : Ty) (p : Code) (x : Den a) : Prop where
  typed : Typed p a
  real : Real a p x

theorem Works.ap {f : Den (a ⇒ₜ b)} {x : Den a}
    (h : Works (a ⇒ₜ b) p f) (e : Works a q x) : Works b (p ⬝ q) (f x) :=
  ⟨h.typed.ap e.typed,h.real _ x e.real⟩

theorem constantK (a b) : Works (a ⇒ₜ b ⇒ₜ a) K (fun x _ => x) :=
  ⟨.k,fun _ _ u _ _ _ => expand (once .drop) u⟩

theorem distribute (a b c) :
    Works ((a ⇒ₜ b ⇒ₜ c) ⇒ₜ (a ⇒ₜ b) ⇒ₜ a ⇒ₜ c) S
      (fun f g x => f x (g x)) :=
  ⟨.sub,fun _ _ u _ _ v _ _ z => expand (once .dist) (u _ _ z _ _ (v _ _ z))⟩

theorem marks (x : Nat) : Works nat (numeral x) x := ⟨num x,⟨0,.stay⟩⟩

theorem succFunc : Works (nat ⇒ₜ nat) inc Nat.succ := by
  refine ⟨.s,?_⟩
  rintro _ _ ⟨_,e⟩
  exact ⟨_,inRight inc e⟩

theorem iterate (a) :
    Works (a ⇒ₜ (a ⇒ₜ a) ⇒ₜ nat ⇒ₜ a) iter (fun z f n => repeatOp f n z) := by
  refine ⟨.it,?_⟩
  rintro z x h f g k t n ⟨_,d⟩
  apply expand ⟨_,inRight (iter ⬝ z ⬝ f) d⟩
  clear d
  induction (show Nat from n) with
  | zero => exact expand (once .stop) h
  | succ i ih => exact expand (once .more) (k _ _ ih)

def hold (t) := K ⬝ t
def feed (p q) := S ⬝ p ⬝ q
def ident := feed K K

theorem Works.holdAt {x : Den b} (h : Works b p x) (a) :
    Works (a ⇒ₜ b) (hold p) (fun _ => x) :=
  (constantK b a).ap h

theorem Works.feeding {f : Den (a ⇒ₜ b ⇒ₜ c)} {g : Den (a ⇒ₜ b)}
    (h : Works (a ⇒ₜ b ⇒ₜ c) p f) (e : Works (a ⇒ₜ b) q g) :
    Works (a ⇒ₜ c) (feed p q) (fun i => f i (g i)) :=
  ((distribute a b c).ap h).ap e

theorem identityAt (a) : Works (a ⇒ₜ a) ident (fun t => t) :=
  (constantK a (a ⇒ₜ a)).feeding (constantK a a)

abbrev NN := Ty.fn nat nat

def plusBy := feed (feed (hold iter) ident) (hold inc)
def timesBy := feed (hold (iter ⬝ zero)) plusBy
def arrowCode :=
  feed (feed (feed (feed (hold iter) timesBy) (hold (iter ⬝ numeral 1))) ident) ident

theorem plusWorks : Works (nat ⇒ₜ NN) plusBy (fun (x y : Nat) => x+y) := by
  have z := (((iterate nat).holdAt nat).feeding (identityAt nat)).feeding (succFunc.holdAt nat)
  have eq : (fun x y => repeatOp Nat.succ y x) = (fun (x y : Nat) => x+y) := by
    funext x y
    induction y with
    | zero => rfl
    | succ y ih => rw [repeatOp,ih]; rfl
  rw [← eq]
  exact z

theorem timesWorks : Works (nat ⇒ₜ NN) timesBy (fun (x y : Nat) => x*y) := by
  have z := (((iterate nat).ap (marks 0)).holdAt nat).feeding plusWorks
  have eq : (fun (x y : Nat) => repeatOp (fun v => x+v) y 0) = (fun (x y : Nat) => x*y) := by
    funext x y
    induction y with
    | zero => rfl
    | succ y ih => rw [repeatOp,ih,Nat.mul_succ,Nat.add_comm]
  rw [← eq]
  exact z

def diagonalArrow (n : Nat) := arrows n n n

theorem arrowWorks : Works NN arrowCode diagonalArrow := by
  have p := ((iterate NN).holdAt nat).feeding timesWorks
  have q := p.feeding (((iterate nat).ap (marks 1)).holdAt nat)
  have t := (q.feeding (identityAt nat)).feeding (identityAt nat)
  have r (x k : Nat) : repeatOp (fun f y => repeatOp f y 1)
      k (fun y => x*y) = arrows x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [repeatOp,ih]; rfl
  have eq : diagonalArrow = fun x =>
      repeatOp (fun f y => repeatOp f y 1) x (fun y => x*y) x :=
    funext (fun x => (congrFun (r x x) x).symm)
  rw [eq]
  exact t

end Calculus

end
end TreeColors

/- ColorTime.lean -/
/-! A single input-independent program first computes an iteration
count, then exposes that many separate iterator contractions. -/
namespace TreeColors
noncomputable section
namespace Calculus
open Ty Code Rewrite PlotScale
local infixl:68 " ⬝ " => Code.app

def loop (p k : Code) := feed (feed (feed (hold iter) ident) (hold p)) k
def raiseBy (p) := loop p ident
def clock := loop arrowCode (raiseBy (raiseBy arrowCode))
def timer := feed (hold (iter ⬝ zero ⬝ ident)) clock
def lift (f : Rate) := fun x => repeatOp f x x
def tally (x) := repeatOp diagonalArrow (lift (lift diagonalArrow) x) x

theorem loopingCode {p k f g} (u : Works NN p f) (v : Works NN k g) :
    Works NN (loop p k) (fun x => repeatOp f (g x) x) :=
  ((((iterate nat).holdAt nat).feeding (identityAt nat)).feeding (u.holdAt nat)).feeding v

theorem liftCode {p f} (u : Works NN p f) : Works NN (raiseBy p) (lift f) :=
  loopingCode u (identityAt nat)

theorem exactClock : Works NN clock tally :=
  loopingCode arrowWorks (liftCode (liftCode arrowWorks))

theorem timerType : Typed timer NN :=
  ((((iterate nat).ap (marks 0)).ap (identityAt nat)).holdAt nat).feeding exactClock |>.typed

theorem budget : size timer ≤ 256 := by decide +kernel

theorem burn (k : Nat) :
    ∃ y, Path Forward k (iter ⬝ zero ⬝ ident ⬝ numeral k) y := by
  induction k with
  | zero => exact ⟨_,.stay⟩
  | succ k ih =>
    obtain ⟨y,g⟩ := ih
    exact ⟨_,.via Step.more (inRight ident g)⟩

theorem timerRun (n : Nat) :
    ∃ k, tally n < k ∧ ∃ y, Path Forward k (timer ⬝ numeral n) y := by
  obtain ⟨m,b⟩ := (show Leads (clock ⬝ numeral n) (numeral (tally n))
    from (exactClock.ap (marks n)).real)
  obtain ⟨y,e⟩ := burn (tally n)
  have p := chain (inRight (iter ⬝ zero ⬝ ident) b) e
  exact ⟨m+tally n+1+1,by omega,y,.via Step.dist (.via (Step.left Step.drop) p)⟩

def Bounds (f g : Rate) := ∀ x y, 4 ≤ x → x ≤ y → f x ≤ g y

theorem repeatBound {f g : Rate} (h : Bounds f g) (s : ∀ i, 4 ≤ i → i ≤ f i)
    {x y} (u : 4 ≤ x) (v : x ≤ y) {j k : Nat} (l : j ≤ k) :
    repeatOp f j x ≤ repeatOp g k y := by
  have a (i) : 4 ≤ repeatOp f i x := by
    induction i with
    | zero => exact u
    | succ i ih => exact Nat.le_trans ih (s _ ih)
  have b (i) : repeatOp f i x ≤ repeatOp g i y := by
    induction i with
    | zero => exact v
    | succ i ih => exact h _ _ (a i) ih
  induction l with
  | refl => exact b j
  | @step m _ ih => exact Nat.le_trans (s _ (a j)) (h _ _ (a j) ih)

theorem timerBound {n} (h : 4 ≤ n) : repeatOp unit (Radix.window n) n ≤ tally n := by
  have a : Bounds unit diagonalArrow := fun x y t l => Nat.le_trans (monotone t l)
    (levels (by omega : 2 ≤ y) (Nat.sub_le _ 2) y)
  have z : ∀ i, 4 ≤ i → i ≤ unit i := fun _ u => Nat.le_of_lt (rise u)
  have b : Bounds Radix.towerStep (lift diagonalArrow) := fun _ _ t l => repeatBound a z t l l
  have c : ∀ i, 4 ≤ i → i ≤ Radix.towerStep i :=
    fun i u => Nat.le_of_lt (steps u (by omega : 0 < i))
  exact repeatBound a z h (Nat.le_refl _)
    (repeatBound b c h (Nat.le_refl _) (Nat.le_refl _))

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (Radix.window n) n < run n := by
  obtain ⟨k,r,y,p⟩ := timerRun n
  have s := (attained (by omega : 1 ≤ n)).2 k
    ⟨timer,y,Nat.le_trans budget h,timerType,p⟩
  exact Nat.lt_of_le_of_lt (timerBound (by omega : 4 ≤ n)) (Nat.lt_of_lt_of_le r s)

end Calculus

theorem fifteenthLarge : 256 ≤ fifteenthEntry := by
  have h := thirteenthLarge
  have a : 256 ≤ thirteenthEntry * thirteenthEntry :=
    Nat.le_trans (by decide : 256 ≤ 64*64) (Nat.mul_le_mul h h)
  have b : 256 ≤ PlotScale.unit thirteenthEntry :=
    Nat.le_trans a (PlotScale.levels (by omega : 2 ≤ thirteenthEntry) (Nat.zero_le _) _)
  exact Nat.le_trans b (Nat.le_of_lt (Nat.lt_trans PlotScale.fourteenthJump fifteenthWins))

namespace PlotScale

theorem sixteenthJump : repeatOp unit (Radix.window fifteenthEntry) fifteenthEntry < sixteenthEntry :=
  Calculus.lower fifteenthLarge

end PlotScale

theorem sixteenthWins : fifteenthEntry < sixteenthEntry := by
  have h : 4 ≤ fifteenthEntry := Nat.le_trans (by decide : 4 ≤ 256) fifteenthLarge
  exact Nat.lt_trans (PlotScale.steps h (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) h) (Radix.whole h))) PlotScale.sixteenthJump

end
end TreeColors

/- ColorCensus.lean -/
/-! Counting distinct reachable states of finitely branching systems. -/
namespace TreeColors
open Classical
noncomputable section
namespace Census
open Rewrite

variable {A : Type}

def Finite (R : A → A → Prop) := ∀ x, ∃ l : List A, ∀ y, R x y → y ∈ l
def Terminates (R : A → A → Prop) (x : A) := Acc (fun y x => R x y) x
def Seen (R : A → A → Prop) (x y : A) := ∃ k, Path R k x y
def Covers (R : A → A → Prop) (x : A) (s : List A) :=
  ∀ y, Seen R x y → y ∈ s
def count (R : A → A → Prop) (x : A) :=
  minimum (fun k => ∃ s, Covers R x s ∧ s.length = k)

variable {R : A → A → Prop} {x y : A}

theorem finite (f : Finite R) (h : Terminates R x) : ∃ s, Covers R x s := by
  induction h with
  | intro x _ ih =>
    obtain ⟨l,p⟩ := f x
    have g (y : A) : ∃ s, R x y → Covers R y s := by
      by_cases a : R x y
      · obtain ⟨s,v⟩ := ih y a
        exact ⟨s,fun _ => v⟩
      exact ⟨[],fun t => False.elim (a t)⟩
    refine ⟨x::l.flatMap (fun y => choose (g y)),?_⟩
    rintro z ⟨k,r⟩
    cases r with
    | stay => exact List.mem_cons_self
    | @via k _ y _ e w =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨y,p y e,choose_spec (g y) e z ⟨k,w⟩⟩)

theorem exactCount (f : Finite R) (h : Terminates R x) :
    (∃ l, Covers R x l ∧ l.length = count R x) ∧
      ∀ l, Covers R x l → count R x ≤ l.length := by
  obtain ⟨s,b⟩ := finite f h
  obtain ⟨a,d⟩ := minimumSpec (P:=fun k => ∃ l, Covers R x l ∧ l.length = k)
    ⟨_,s,b,rfl⟩
  exact ⟨a,fun l p => d _ ⟨l,p,rfl⟩⟩

theorem noCycle (h : Terminates R x) : ∀ y, R x y → ¬Seen R y x := by
  induction h with
  | intro x _ ih =>
    rintro y e ⟨k,t⟩
    cases t with
    | stay => exact ih _ e _ e ⟨0,.stay⟩
    | via r w => exact ih _ e _ r ⟨_,chain w (.via e .stay)⟩

theorem chainSize {k} (h : Terminates R x) (p : Path R k x y) (l)
    (c : Covers R x l) : k < l.length := by
  induction p generalizing l with
  | @stay x =>
    have t := c x ⟨0,.stay⟩
    exact List.length_pos_of_mem t
  | @via m x u v e _ ih =>
    have b : Covers R u (l.erase x) := by
      rintro y ⟨i,s⟩
      have d : y ≠ x := by
        rintro rfl
        exact noCycle h _ e ⟨i,s⟩
      exact (List.mem_erase_of_ne d).mpr (c y ⟨i+1,.via e s⟩)
    have g := ih (h.inv e) _ b
    rw [List.length_erase_of_mem (c x ⟨0,.stay⟩)] at g
    omega

theorem more {k} (f : Finite R) (h : Terminates R x) (p : Path R k x y) :
    k < count R x := by
  obtain ⟨l,t,e⟩ := (exactCount f h).1
  rw [← e]
  exact chainSize h p l t

end Census

end
end TreeColors

/- ColorReactor.lean -/
/-! One control token, two storage places and a finite ladder of
catalyst levels. Every move consumes and produces fixed multisets.
One may leave a phase early, even if another reaction remains enabled. -/
namespace TreeColors
noncomputable section
namespace Reactor

inductive Mark
  | idle (a b : Nat) (r : Rate)
  | hot (k a b : Nat) (r : Rate)
  | cold (a b : Nat) (r : Rate)
open Mark

def put (k : Nat) (r : Rate) : Rate := fun i => if i = k then r i + 1 else r i
def noneLeft : Rate := fun _ => 0
def start (n : Nat) := idle n 0 (put n noneLeft)

inductive React (n : Nat) : Mark → Mark → Prop
  | release {a b r} : React n (idle a b (put 0 r)) (idle (a+1) b r)
  | activate {k a b r} : k < n → React n (idle a b (put (k+1) r)) (hot k a b r)
  | transfer {k a b r} : React n (hot k (a+1) b r) (hot k a (b+1) (put k r))
  | switch {k a b r} : React n (hot k a b r) (cold a b (put k r))
  | returnOne {a b r} : React n (cold a (b+1) r) (cold (a+1) b r)
  | reset {a b r} : React n (cold a b r) (idle a b r)

def total (n : Nat) := Census.count (React n) (start n)

end Reactor

def seventeenthEntry := Reactor.total sixteenthEntry

namespace Reactor
open Mark

def take (k : Nat) (r : Rate) : Rate := fun i => if i = k then r i - 1 else r i

theorem cancel (k r) : take k (put k r) = r := by
  funext i
  by_cases h : i = k <;> simp [take,put,h]

theorem finite (n) : Census.Finite (React n) := by
  intro x
  cases x with
  | idle a b r =>
    refine ⟨idle (a+1) b (take 0 r) :: (List.range n).map
      (fun k => hot k a b (take (k+1) r)),?_⟩
    intro y e
    cases e with
    | release => rw [cancel]; exact List.mem_cons_self
    | @activate k a b r h =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨k,List.mem_range.mpr h,by rw [cancel]⟩)
  | hot k a b r =>
    refine ⟨[hot k (a-1) (b+1) (put k r),cold a b (put k r)],?_⟩
    intro y e
    cases e <;> simp
  | cold a b r =>
    refine ⟨[cold (a+1) (b-1) r,idle a b r],?_⟩
    intro y e
    cases e <;> simp

def Lower (n : Nat) (x y : Rate) :=
  ∃ i, i < n ∧ x i < y i ∧ ∀ j, i < j → j < n → x j = y j

theorem well (n : Nat) : WellFounded (Lower n) := by
  induction n with
  | zero => exact ⟨fun _ => .intro _ (fun _ ⟨_,t,_⟩ => False.elim (Nat.not_lt_zero _ t))⟩
  | succ n ih =>
    have aux (k) : ∀ y, y n = k → Acc (Lower (n+1)) y := by
      induction k using Nat.strongRecOn with
      | ind k outer =>
        intro y
        induction y using ih.induction with
        | h y inner =>
          intro e
          constructor
          rintro x ⟨i,t,r,v⟩
          by_cases s : i = n
          · subst i
            exact outer (x n) (by omega) x rfl
          exact inner x ⟨i,by omega,r,fun j a b => v j a (by omega)⟩
            ((v n (by omega) (by omega)).trans e)
    exact ⟨fun y => aux _ y rfl⟩

def Above (j : Nat) (r s : Rate) :=
  r j < s j ∧ ∀ l, j < l → r l = s l

theorem drops (k r) : Above k r (put k r) := by
  constructor
  · simp [put]
  intro j h
  simp [put,show j ≠ k by omega]

theorem below {j r s} (h : Above (j+1) r s) : Above (j+1) (put j r) s := by
  constructor
  · simpa [put] using h.1
  intro l g
  simp [put,show l ≠ j by omega,h.2 l g]

theorem stops (n) (r) : ∀ a b, Census.Terminates (React n) (idle a b r) := by
  induction r using (well (n+1)).induction with
  | h r ih =>
    have done (s) (h : Lower (n+1) s r) (a b) : Census.Terminates (React n) (cold a b s) := by
      induction b generalizing a with
      | zero =>
        constructor
        intro y e
        cases e
        exact ih s h a 0
      | succ b u =>
        constructor
        intro y e
        cases e with
        | reset => exact ih s h _ _
        | returnOne => exact u _
    have active (k) (p : k < n) (s) (d : Above (k+1) s r) (a b) :
        Census.Terminates (React n) (hot k a b s) := by
      induction a generalizing s b with
      | zero =>
        constructor
        intro y e
        cases e
        exact done _ ⟨k+1,by omega,(below d).1,fun j g _ => (below d).2 j g⟩ _ _
      | succ a u =>
        constructor
        intro y e
        cases e with
        | transfer => exact u _ (below d) _
        | switch => exact done _ ⟨k+1,by omega,(below d).1,fun j g _ => (below d).2 j g⟩ _ _
    intro a b
    constructor
    intro y e
    cases e with
    | @release _ _ s =>
      exact ih s ⟨0,by omega,(drops _ s).1,fun j l _ => (drops _ s).2 j l⟩ _ _
    | activate h => exact active _ h _ (drops _ _) _ _

end Reactor

end
end TreeColors

/- ColorReactionScale.lean -/
/-! An explicit firing order. No zero-test or priority rule occurs
in the network. The strategy chooses when to switch phases. -/
namespace TreeColors
noncomputable section
namespace Reactor
open Mark Rewrite Vectors

def pile (k m : Nat) (s : Rate) := repeatOp (put k) m s
def Goes (n : Nat) (x y : Mark) := ∃ i, Path (React n) i x y

variable {n : Nat} {x y z : Mark}

theorem Goes.next (r : Goes n x y) (t : Goes n y z) : Goes n x z := by
  obtain ⟨_,p⟩ := r
  obtain ⟨_,q⟩ := t
  exact ⟨_,chain p q⟩

theorem once (e : React n x y) : Goes n x y := ⟨1,.via e .stay⟩

theorem heat (n k a b s) :
    Goes n (hot k a b s) (cold 0 (a+b) (pile k (a+1) s)) := by
  induction a generalizing b s with
  | zero => rw [Nat.zero_add]; exact once .switch
  | succ a ih =>
    rw [show a+1+b=a+(b+1) by omega]
    unfold pile
    rw [turn]
    exact (once .transfer).next (ih _ _)

theorem cool (n a b s) : Goes n (cold a b s) (idle (a+b) 0 s) := by
  induction b generalizing a with
  | zero => exact once .reset
  | succ b ih =>
    rw [show a+(b+1)=a+1+b by omega]
    exact (once .returnOne).next (ih _)

theorem full (d) (h : d ≤ n) (a s) :
    Goes n (idle a 0 (put d s)) (idle (finish d a) 0 s) := by
  induction d generalizing a s with
  | zero => exact once .release
  | succ d ih =>
    have fire (m b) : Goes n (idle b 0 (pile d m s)) (idle (repeatOp (finish d) m b) 0 s) := by
      induction m generalizing b with
      | zero => exact ⟨0,.stay⟩
      | succ m v =>
        rw [turn (finish d)]
        exact (ih (by omega) _ _).next (v _)
    have z := ((once (React.activate (n:=n) (k:=d) (a:=a) (b:=0) (r:=s) (by omega))).next
      (heat n d a 0 s)).next (cool n 0 a _)
    rw [Nat.zero_add] at z
    exact z.next (fire (a+1) a)

def stores : Mark → Nat
  | idle a b _ | hot _ a b _ | cold a b _ => a+b

theorem output {m} (p : Path (React n) m x y) : stores y ≤ stores x + m := by
  induction p with
  | stay => exact Nat.le_refl _
  | via e _ ih => cases e <;> simp only [stores] at * <;> omega

theorem payoff {n} (h : 4 ≤ n) : PlotScale.unit n + n < finish n n := by
  let r := n-3
  let t := repeatOp (finish (0+r+2)) n n
  have p : arrows n (r+1) n ≤ t :=
    compareRepeats (grows (0+r)) (scale h r 0) (by omega : 1 ≤ n) (Nat.le_refl n) n
  have q : n ≤ t := longer (grows (0+r)) _ (Nat.zero_le _)
  have u : t+t+1 ≤ finish (0+r+3) n := by
    rw [finish]; exact double (0+r+1) t
  rw [show 0+r+3=n by unfold r; omega] at u
  rw [show r+1=n-2 by unfold r; omega] at p
  unfold PlotScale.unit
  omega

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < total n := by
  obtain ⟨m,t⟩ := full n (Nat.le_refl n) n noneLeft
  have g : m < total n := Census.more (finite n) (stops n _ _ _) t
  have v := output t
  simp only [stores,Nat.add_zero] at v
  have p := payoff h
  omega

end Reactor

theorem sixteenthLarge : 256 ≤ sixteenthEntry :=
  Nat.le_trans fifteenthLarge (Nat.le_of_lt sixteenthWins)

namespace PlotScale

theorem seventeenthJump : unit sixteenthEntry < seventeenthEntry :=
  Reactor.lower (Nat.le_trans (by decide : 4 ≤ 256) sixteenthLarge)

end PlotScale

theorem seventeenthWins : sixteenthEntry < seventeenthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 256) sixteenthLarge))
    PlotScale.seventeenthJump

end
end TreeColors

/- ColorLine.lean -/
/-! Variable words. A line has one or more holes, all filled alike.
A frame concatenates lines with independently chosen letters. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

abbrev Word := List Nat
abbrev Line := List (Option Nat)
abbrev Frame := List Line

def Good (a : Nat) (w : Word) := ∀ x ∈ w, x < a
def Valid (a : Nat) (l : Line) := none ∈ l ∧ ∀ x, some x ∈ l → x < a
def Fit (a : Nat) (s : Frame) := ∀ l ∈ s, Valid a l
def fill (l : Line) (i : Nat) := l.map (fun t => t.getD i)
def width (s : Frame) := s.flatten.length
def spread : Frame → Word → Word
  | l::s,i::w => fill l i ++ spread s w
  | _,_ => []

def menu (a k : Nat) := words (List.range a) k

variable {a k : Nat} {l : Line} {s : Frame} {u v : Word}

theorem join (p : Good a u) (q : Good a v) : Good a (u++v) :=
  fun x m => (List.mem_append.mp m).elim (p x) (q x)

theorem goodFill (b : Valid a l) {i} (h : i < a) : Good a (fill l i) := by
  intro x m
  obtain ⟨_|z,p,rfl⟩ := List.mem_map.mp m
  · exact h
  exact b.2 _ p

theorem widthStep (l : Line) (s) : width (l::s) = l.length + width s := by
  simp [width]

theorem lengthFill (l : Line) (i) : (fill l i).length = l.length :=
  List.length_map _

theorem widthGE (p : Fit a s) : s.length ≤ width s := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons l s ih =>
    have g := List.length_pos_of_mem (p _ List.mem_cons_self).1
    have z := ih (fun x b => p x (List.mem_cons_of_mem _ b))
    rw [List.length_cons,widthStep]
    omega

theorem fits (p : Fit a s) (e : u.length = s.length) (d : Good a u) :
    Good a (spread s u) ∧ (spread s u).length = width s := by
  induction s generalizing u with
  | nil => exact ⟨by simp [Good,spread],rfl⟩
  | cons l s ih =>
    cases u with
    | nil => simp at e
    | cons i w =>
      obtain ⟨g,t⟩ := ih (u:=w) (fun x m => p x (List.mem_cons_of_mem _ m))
        (Nat.succ.inj e) (fun x m => d x (List.mem_cons_of_mem _ m))
      rw [spread]
      exact ⟨join (goodFill (p l List.mem_cons_self) (d _ List.mem_cons_self)) g,
        by rw [List.length_append,lengthFill,t,widthStep]⟩

theorem has (p : Good a u) (h : u.length ≤ k) : u ∈ menu a k :=
  wordsMem h (fun _ b => List.mem_range.mpr (p _ b))

theorem duplicate {X : Type} (L : List X) (f : Nat → X) (b : ∀ i, i ≤ L.length → f i ∈ L) :
    ∃ i j, i < j ∧ j ≤ L.length ∧ f i = f j := by
  apply Classical.byContradiction
  intro d
  let l := (List.range (L.length+1)).map f
  have m : l.Nodup := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp_of_mem (fun _ t p e =>
      d ⟨_,_,p,Nat.le_of_lt_succ (List.mem_range.mp t),e⟩)
  have g : l.length ≤ L.length := m.length_le_of_subset (by
    intro y t
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp t
    exact b _ (Nat.le_of_lt_succ (List.mem_range.mp v)))
  simp [l] at g; omega

def Rule (a : Nat) (f : Nat → Nat) (X : Type) (L : List X) (N : Nat) :=
  ∀ C : Word → X, (∀ w, C w ∈ L) →
    ∃ l, Valid a l ∧ l.length = N ∧ ∀ i, i < a → C (fill l i) = C (fill l (f i))

def freeze (a i : Nat) := if i = a then 0 else i

theorem pairLine (a) (X : Type) (L : List X) : Rule (a+1) (freeze a) X L L.length := by
  intro C b
  let k := L.length
  let w := fun i => List.replicate i 0 ++ List.replicate (k-i) a
  obtain ⟨i,j,u,v,g⟩ := duplicate L (fun t => C (w t)) (fun _ _ => b _)
  let l := List.replicate i (some 0) ++ List.replicate (j-i) none ++
    List.replicate (k-j) (some a)
  have good : Valid (a+1) l := by
    constructor
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega,rfl⟩))
    intro x t
    simp [l,List.mem_replicate] at t
    omega
  have left : fill l a = w i := by
    simp only [fill,l,List.map_append,List.map_replicate,Option.getD_some,Option.getD_none,
      List.append_assoc,List.replicate_append_replicate]
    rw [show j-i+(k-j) = k-i by unfold k; omega]
  have right : fill l 0 = w j := by
    simp only [fill,l,List.map_append,List.map_replicate,Option.getD_some,Option.getD_none,
      List.replicate_append_replicate]
    rw [Nat.add_sub_of_le (Nat.le_of_lt u)]
  refine ⟨l,good,by simp [l,k]; omega,?_⟩
  intro t _
  by_cases e : t = a
  · rw [e,freeze,ite_eq_left rfl,left,right]; exact g
  rw [freeze,ite_eq_right e]

end Alphabet

end
end TreeColors

/- ColorAlphabet.lean -/
/-! Amplify a one-variable invariance property to any number of
independent variables. The palette is allowed to consist of color tables. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

def Lines (a : Nat) (f : Nat → Nat) :=
  ∀ (X : Type) (L : List X), ∃ N, Rule a f X L N

def Flat (a k : Nat) (f : Nat → Nat) (X : Type) (L : List X) (N : Nat) :=
  ∀ C : Word → X, (∀ w, C w ∈ L) →
    ∃ s, Fit a s ∧ s.length = k ∧ width s = N ∧
      ∀ w, Good a w → w.length = k → C (spread s w) = C (spread s (w.map f))

def charts {X : Type} (L : List X) (ws : List Word) := words L ws.length

theorem chart {X : Type} {L : List X} (ws : List Word) (f : Word → X)
    (b : ∀ u, f u ∈ L) : ws.map f ∈ charts L ws :=
  wordsMem (by simp) (by rw [List.forall_mem_map]; exact fun _ _ => b _)

theorem amplify {a f} (h : Lines a f) (preserve : ∀ i, i < a → f i < a) (k : Nat) :
    ∀ (X : Type) (L : List X), ∃ N, Flat a k f X L N := by
  induction k with
  | zero =>
    intro X L
    refine ⟨0,fun C _ => ⟨[],by simp [Fit],rfl,rfl,?_⟩⟩
    intro w _ _
    rfl
  | succ k ih =>
    intro X L
    let V := menu a k
    obtain ⟨j,m⟩ := h _ (charts L V)
    let U := menu a j
    obtain ⟨t,r⟩ := ih _ (charts L U)
    refine ⟨j+t,?_⟩
    intro C b
    obtain ⟨s,u,z,y,q⟩ := r (fun v => U.map (fun p => C (p++v))) (fun _ => chart _ _ (fun _ => b _))
    obtain ⟨l,o,d,w⟩ := m (fun p => V.map (fun v => C (p++spread s v)))
      (fun _ => chart _ _ (fun _ => b _))
    refine ⟨l::s,?_,by simp [z],by rw [widthStep,d,y],?_⟩
    · intro l e
      rcases List.mem_cons.mp e with rfl|i
      · exact o
      exact u l i
    rintro (_|⟨i,v⟩) g e
    · simp at e
    have e' : v.length = k := Nat.succ.inj e
    have gv : Good a v := fun _ x => g _ (List.mem_cons_of_mem _ x)
    have gi := g _ List.mem_cons_self
    have p := List.map_inj_left.mp (q v gv e') (fill l i)
      (has (goodFill o gi) (Nat.le_of_eq ((lengthFill _ _).trans d)))
    have t := List.map_inj_left.mp (w i gi)
    have keep : v.map f ∈ V := by
      apply has _ (by simp [e'])
      intro x m
      obtain ⟨z,y,rfl⟩ := List.mem_map.mp m
      exact preserve _ (gv z y)
    exact p.trans (t _ keep)

def plug (l : Line) (e : Option Nat) :=
  l.map (fun i => i.orElse (fun _ => e))

def build : Frame → Line → Line
  | l::s,e::v => plug l e ++ build s v
  | _,_ => []

theorem buildSpec {a s v} (u : Fit a s) (e : List.length v = s.length)
    (g : ∀ i, some i ∈ v → i < a) :
    (build s v).length = width s ∧ (none ∈ v → none ∈ build s v) ∧
    (∀ i, some i ∈ build s v → i < a) ∧
    ∀ x, fill (build s v) x = spread s (fill v x) := by
  induction s generalizing v with
  | nil => cases v <;> simp [width,build,fill,spread] at *
  | cons l s ih =>
    cases v with
    | nil => simp at e
    | cons c v =>
      obtain ⟨w,n,b,f⟩ := ih (fun _ m => u _ (List.mem_cons_of_mem _ m)) (v:=v)
        (Nat.succ.inj e) (fun _ h => g _ (List.mem_cons_of_mem _ h))
      have ok := u l List.mem_cons_self
      rw [build]
      refine ⟨by rw [List.length_append,w,widthStep]; simp [plug],?_,?_,?_⟩
      · intro h
        rcases List.mem_cons.mp h with rfl|m
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨none,ok.1,rfl⟩)
        exact List.mem_append_right _ (n m)
      · intro i m
        rcases List.mem_append.mp m with t|t
        · obtain ⟨_|j,r,v⟩ := List.mem_map.mp t
          · exact g _ (List.mem_cons.mpr (.inl v.symm))
          exact ok.2 _ ((show some j = some i from v) ▸ r)
        exact b i t
      intro x
      have z : fill (plug l c) x = fill l (c.getD x) := by
        unfold plug fill
        rw [List.map_map]
        apply List.map_congr_left
        rintro (_|_) _
        · rfl
        rfl
      rw [show fill (c::v) x = c.getD x :: fill v x from rfl,spread]
      rw [show fill (plug l c ++ build s v) x = fill (plug l c) x ++ fill (build s v) x from
        List.map_append,z,f]

/-- Hales-Jewett for a finite alphabet. -/
theorem hj (a : Nat) : Lines (a+1) (fun _ => 0) := by
  induction a with
  | zero =>
    intro X L
    refine ⟨1,fun C _ => ⟨[none],by simp [Valid],rfl,?_⟩⟩
    intro i h
    rw [show i=0 by omega]
  | succ a ih =>
    intro X L
    obtain ⟨k,y⟩ := ih X L
    have d : Lines (a+1+1) (freeze (a+1)) := fun A B => ⟨_,pairLine _ A B⟩
    have r (i) (h : i < a+1+1) : freeze (a+1) i < a+1+1 := by
      unfold freeze; split <;> omega
    obtain ⟨N,z⟩ := amplify d r k X L
    refine ⟨N,?_⟩
    intro C b
    obtain ⟨s,g,t,w,f⟩ := z C b
    obtain ⟨v,u,l,p⟩ := y (fun q => C (spread s q)) (fun _ => b _)
    obtain ⟨i,m,j,e⟩ := buildSpec g (v:=v) (l.trans t.symm)
      (fun x h => Nat.lt_succ_of_lt (u.2 x h))
    refine ⟨_,⟨m u.1,j⟩,i.trans w,?_⟩
    intro x h
    rw [e,e]
    by_cases a' : x < a+1
    · exact p x a'
    have xeq : x = a+1 := by omega
    have ok : Valid (a+1+1) v := ⟨u.1,fun q c => Nat.lt_succ_of_lt (u.2 q c)⟩
    have eq : (fill v x).map (freeze (a+1)) = fill v 0 := by
      unfold fill
      rw [List.map_map]
      apply List.map_congr_left
      rintro (_|q) z
      · simp [freeze,xeq]
      have t := u.2 q z
      simp [freeze,show q ≠ a+1 by omega]
    exact (f _ (goodFill ok h) ((lengthFill _ _).trans l)).trans
      (congrArg (fun q => C (spread s q)) eq)

def Box (a : Nat) (s : Frame) (P : Word → Prop) :=
  ∀ w, Good a w → w.length = s.length → P (spread s w)

theorem multidimensional {a} (h : 0 < a) (k : Nat) (X : Type) (L : List X)
    (C : Word → X) (b : ∀ w, C w ∈ L) :
    ∃ s, Fit a s ∧ s.length = k ∧ ∃ c, Box a s (fun w => C w = c) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  obtain ⟨_,t⟩ := amplify (hj a) (fun _ _ => Nat.succ_pos _) k X L
  obtain ⟨s,u,r,_,j⟩ := t C b
  refine ⟨s,u,r,C (spread s (List.replicate k 0)),?_⟩
  intro w e m
  have y : w.map (fun _ => 0) = List.replicate w.length 0 := by
    clear m
    induction w with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.map_cons,List.length_cons,List.replicate_succ,ih (fun _ p => e _ (List.mem_cons_of_mem _ p))]
  have p := j w e (m.trans r)
  rwa [y,m,r] at p

end Alphabet

end
end TreeColors

/- ColorRich.lean -/
/-! A free ultrafilter in which every large set contains boxes of
arbitrarily high dimension. Numeric codes only transport word data. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

open Blocks Maximal

def pair (i j : Nat) := (i+j)*(i+j)+i+1
def encode : Word → Nat
  | [] => 0
  | i::w => pair i (encode w)

def lengthOf (i : Nat) :=
  if h : ∃ w, encode w = i then (choose h).length else 0

theorem pairLT {i j x y} (h : i+j < x+y) : pair i j < pair x y := by
  have s := Nat.mul_le_mul h h
  change (i+j+1)*(i+j+1) ≤ (x+y)*(x+y) at s
  rw [Nat.succ_mul,Nat.mul_succ] at s
  unfold pair
  omega

theorem pairInj {i j x y} (h : pair i j = pair x y) : i = x ∧ j = y := by
  have e : i+j = x+y :=
    Nat.le_antisymm (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (pairLT a) h.symm))
      (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (pairLT a) h))
  unfold pair at h
  rw [e] at h
  omega

theorem inj {u v} (e : encode u = encode v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [encode,pair] at *
  | cons i u ih =>
    cases v with
    | nil => simp [encode,pair] at e
    | cons j v =>
      obtain ⟨rfl,t⟩ := pairInj e
      rw [ih t]

theorem measures (w) : lengthOf (encode w) = w.length := by
  have e : ∃ v, encode v = encode w := ⟨w,rfl⟩
  rw [lengthOf,dite_eq_left e,inj (choose_spec e)]

theorem pays (w : Word) : w.length ≤ encode w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    have r : i+encode w ≤ (i+encode w)*(i+encode w) := by
      by_cases p : 0 < i+encode w
      · have := Nat.mul_le_mul_left (i+encode w) (show 1 ≤ i+encode w from p)
        rwa [Nat.mul_one] at this
      omega
    rw [List.length_cons,encode,pair]
    omega

def Thick (a : Nat) (p : SetN) :=
  ∀ k, ∃ s, Fit a s ∧ k ≤ s.length ∧ Box a s (fun w => p (encode w))

def needs (a : Nat) : Collection := fun p => ¬Thick a (opp p)

theorem avoidAll {a} {l : List SetN} (h : From (needs a) l) :
    ∃ k, ∀ p ∈ l, ∀ s, Fit a s → k ≤ s.length →
      ¬Box a s (fun w => ¬p (encode w)) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨k,b⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    have g : ¬Thick a (opp p) := h _ List.mem_cons_self
    obtain ⟨j,t⟩ := Classical.not_forall.mp g
    refine ⟨k+j,?_⟩
    intro q u s v r e
    rcases List.mem_cons.mp u with rfl|d
    · exact t ⟨s,v,by omega,e⟩
    exact b q d s v (by omega) e

theorem zeros {a} (h : 0 < a) (k) : Good a (List.replicate k 0) := by
  intro i m
  rw [(List.mem_replicate.mp m).2]
  exact h

theorem rich {a} (h : 0 < a) :
    ∃ U, Ultra U ∧ ∀ p, U p → Thick a p := by
  have q : Joint (needs a) := by
    intro l e n
    obtain ⟨k,b⟩ := avoidAll e
    let C := fun w => l.map (fun p => decide (p (encode w)))
    have col (w) : C w ∈ words [true,false] l.length :=
      wordsMem (by simp [C]) (fun i _ => by cases i <;> simp)
    obtain ⟨s,g,t,c,v⟩ := multidimensional h (n+k) _ _ C col
    let z := List.replicate s.length 0
    have r : z.length = s.length := List.length_replicate
    have d := (fits g r (zeros h _)).2
    have y := pays (spread s z)
    have j := widthGE g
    refine ⟨encode (spread s z),by omega,?_⟩
    intro p w
    apply Classical.byContradiction
    intro o
    apply b p w s g (by omega)
    intro u m f a
    have i : C (spread s u) = C (spread s z) := (v u m f).trans (v z (zeros h _) r).symm
    have p' := List.map_inj_left.mp i p w
    rw [decide_eq_true a,decide_eq_false o] at p'
    cases p'
  obtain ⟨U,u,d⟩ := extend q
  exact ⟨U,u,fun p v => Classical.byContradiction (fun j => u.clean v (d (a:=opp p) (fun t =>
    j (fun k => by
      obtain ⟨s,g,l,r⟩ := t k
      exact ⟨s,g,l,fun w e b => Classical.byContradiction (r w e b)⟩))))⟩

end Alphabet

end
end TreeColors

/- ColorFrame.lean -/
/-! Simultaneous Ramsey selection of variable-word boxes. Each new box
has more independent holes than the entire width of its predecessor. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

open Blocks Ramsey

def options (a : Nat) (s : Frame) :=
  ((menu a s.length).filter (fun w => decide (Good a w ∧ w.length = s.length))).map
    (fun w => encode (spread s w))

theorem any {a} (h : 0 < a) (s) : ∃ z, z ∈ options a s := by
  have r := zeros h s.length
  have e : (List.replicate s.length 0).length = s.length := List.length_replicate
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨has r (Nat.le_of_eq e),
    decide_eq_true ⟨r,e⟩⟩,rfl⟩⟩

theorem spec {a s z} (g : Fit a s) (h : z ∈ options a s) :
    lengthOf z = width s ∧ z ∈ (menu a (width s)).map encode := by
  obtain ⟨w,p,rfl⟩ := List.mem_map.mp h
  obtain ⟨m,e⟩ := of_decide_eq_true (List.mem_filter.mp p).2
  obtain ⟨v,t⟩ := fits g e m
  exact ⟨(measures _).trans t,List.mem_map.mpr ⟨_,has v (Nat.le_of_eq t),rfl⟩⟩

def consume : Task → Nat → Task
  | (0,P),_ => (0,P)
  | (k+1,P),x => (k,consTest x P)

def advance (a : Nat) (l : List Task) (s : Frame) :=
  l ++ l.flatMap (fun t => (options a s).map (consume t))

variable {U : Collection} {a : Nat}

theorem chooseFrame (u : Ultra U) (rich : ∀ p, U p → Thick a p)
    (l : List Task) (v : ready U l) (m : Nat) :
    ∃ s, Fit a s ∧ m ≤ s.length ∧ ready U (advance a l s) := by
  let L := l.map (fun p x => valid U (consume p x))
  have r : From U L := by
    intro q h
    obtain ⟨⟨_|k,P⟩,b,rfl⟩ := List.mem_map.mp h
    · exact u.all (fun _ => v _ b)
    exact v _ b
  obtain ⟨s,g,t,e⟩ := rich _ (u.hit r) m
  refine ⟨s,g,t,?_⟩
  intro q b
  rcases List.mem_append.mp b with w|w
  · exact v _ w
  obtain ⟨p,h,r⟩ := List.mem_flatMap.mp w
  obtain ⟨i,d,rfl⟩ := List.mem_map.mp r
  obtain ⟨y,z,rfl⟩ := List.mem_map.mp d
  obtain ⟨b,c⟩ := of_decide_eq_true (List.mem_filter.mp z).2
  exact e y b c _ (List.mem_map.mpr ⟨p,h,rfl⟩)

def Tower (a : Nat) (f : Nat → Frame) :=
  (∀ i, Fit a (f i)) ∧ 0 < (f 0).length ∧ ∀ i, width (f i) < (f (i+1)).length

def depths (f : Nat → Frame) : Rate := fun i => width (f i)

theorem Tower.inc {f} (t : Tower a f) : Increases (depths f) :=
  increasesOfStep (fun i => Nat.lt_of_lt_of_le (t.2.2 i) (widthGE (t.1 _)))

def Select (a r : Nat) (f : Nat → Frame) (g z : Rate) :=
  ∀ i, i < r → z i ∈ options a (f (g i))

theorem follows {f : Nat → Frame} {B : Nat → List Task} (ok : ∀ i, ready U (B i))
    (step : ∀ i, B (i+1) = advance a (B i) (f i)) (r : Nat) (P : Test)
    (i : Nat) (e : (r,P) ∈ B i) {g z : Rate}
    (p : Increases g) (j : i ≤ g 0) (m : Select a r f g z) : P (chunk r z) := by
  have keep {i j} (h : i ≤ j) {t} (b : t ∈ B i) : t ∈ B j := by
    induction h with
    | refl => exact b
    | @step k _ ih => rw [step]; exact List.mem_append_left _ ih
  induction r generalizing P i g z with
  | zero => exact ok i _ e
  | succ r ih =>
    have b : (r,consTest (z 0) P) ∈ B (g 0+1) := by
      rw [step]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,keep j e,
        List.mem_map.mpr ⟨_,m 0 (Nat.succ_pos _),rfl⟩⟩)
    exact ih _ _ b (g:=fun i => g (i+1)) (z:=fun i => z (i+1))
      (fun _ _ l => p (Nat.succ_lt_succ l)) (p (Nat.lt_succ_self 0))
      (fun i l => m _ (Nat.succ_lt_succ l))

theorem infinite (ha : 0 < a) (r d : Nat) (C : Paint) (b : ∀ w, C w < d) :
    ∃ f, Tower a f ∧ ∃ c, ∀ g z, Increases g → Select a r f g z → C (chunk r z) = c := by
  obtain ⟨U,u,e⟩ := rich ha
  obtain ⟨c,_,v⟩ := uniform u r d C b
  let P : Test := fun w => C w = c
  let State := Nat × Subtype (ready U)
  let init : State := (1,⟨[(r,P)],by
    intro p h
    rw [List.mem_singleton.mp h]
    exact v⟩)
  let next := fun s : State => chooseFrame u e s.2.val s.2.property s.1
  let x := fun s : State => choose (next s)
  let tr : State → State := fun s =>
    (width (x s)+1,⟨advance a s.2.val (x s),(choose_spec (next s)).2.2⟩)
  let z : Nat → State := Nat.rec init (fun _ s => tr s)
  let f := fun i => x (z i)
  let B := fun i => (z i).2.val
  have h : Tower a f := ⟨fun i => (choose_spec (next (z i))).1,
    (choose_spec (next init)).2.1,fun i => (choose_spec (next (z (i+1)))).2.1⟩
  exact ⟨f,h,c,fun _ _ p m => follows (B:=B) (fun i => (z i).2.property)
    (fun _ => rfl) r P 0 List.mem_cons_self p (Nat.zero_le _) m⟩

end Alphabet

end
end TreeColors

/- ColorWordSpace.lean -/
/-! Extremal width for simultaneous monochromatic fillings. Widths
are strictly below N. The demand depends on the first width. -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet

open Ramsey

def Large (a n r N : Nat) (C : Paint) :=
  ∃ f, Tower a f ∧ depths f (demand n r (depths f)-1) < N ∧
    ∃ c, ∀ g z, Increases g → g (r-1) < demand n r (depths f) →
      Select a r f g z → C (chunk r z) = c

def Counter (a n r d N : Nat) :=
  ∃ C, (∀ w, C w < d) ∧ ¬Large a n r N C

def run (a n r d : Nat) := peak (Counter a n r d)

end Alphabet

def eighteenthEntry := Alphabet.run seventeenthEntry seventeenthEntry seventeenthEntry seventeenthEntry

namespace Alphabet
open Ramsey

def tuples (a r i : Nat) := words ((menu a i).map encode) r
def see (r : Nat) (X : Nat → Paint) : Paint :=
  fun w => X (lengthOf (w.getD (r-1) 0)) w

def Legal (a n r d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < d) ∧ X i = clip (tuples a r i) C) ∧
    ¬Large a n r N (see r X)

theorem charLen {a r f g z} (t : Tower a f) (m : Select a r f g z) {i}
    (h : i < r) : lengthOf (z i) = depths f (g i) := (spec (t.1 _) (m i h)).1

theorem menus {r} (h : 0 < r) (a n d : Nat) : Menus (Legal a n r d) := by
  constructor
  · intro k m x y le e p
    constructor
    · intro i l
      rw [← e i l]
      exact p.1 i (by omega)
    rintro ⟨f,u,l,c,g⟩
    apply p.2
    refine ⟨f,u,Nat.lt_of_lt_of_le l le,c,?_⟩
    intro v z s b t
    have q : depths f (v (r-1)) < k := Nat.lt_of_le_of_lt (weak u.inc (by omega)) l
    have w : lengthOf ((chunk r z).getD (r-1) 0) < k := by
      rw [endChunk h,charLen u t (by omega : r-1 < r)]
      exact q
    unfold see
    rw [e _ w]
    exact g _ _ s b t
  intro i
  obtain ⟨L,b⟩ := tables (tuples a r i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,c,w⟩ := p.1 i l
  rw [w]
  exact b C c

theorem indexChunk {r z i} (h : i ∈ chunk r z) : ∃ j < r, z j = i := by
  induction r generalizing z with
  | zero => cases h
  | succ r ih =>
    rw [chunk] at h
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨0,Nat.succ_pos _,rfl⟩
    obtain ⟨j,v,q⟩ := ih e
    exact ⟨j+1,Nat.succ_lt_succ v,q⟩

theorem project {a n r d N : Nat} (h : 0 < r) (p : Counter a n r d N) :
    ∃ X, Legal a n r d N X := by
  obtain ⟨C,b,e⟩ := p
  let X := fun i => clip (tuples a r i) C
  refine ⟨X,fun _ _ => ⟨C,b,rfl⟩,?_⟩
  rintro ⟨f,u,l,c,g⟩
  apply e
  refine ⟨f,u,l,c,?_⟩
  intro v z s q t
  have y := g v z s q t
  have m : chunk r z ∈ tuples a r (depths f (v (r-1))) := by
    apply wordsMem (Nat.le_of_eq (lengthChunk _ _))
    intro j w
    obtain ⟨i,k,rfl⟩ := indexChunk w
    obtain ⟨p,rp,eq⟩ := List.mem_map.mp (t i k)
    obtain ⟨o,d⟩ := of_decide_eq_true (List.mem_filter.mp rp).2
    obtain ⟨a',b'⟩ := fits (u.1 _) d o
    exact List.mem_map.mpr ⟨_,has a' (Nat.le_trans (Nat.le_of_eq b')
      (weak u.inc (weak s (by omega : i ≤ r-1)))),eq⟩
  unfold see at y
  rw [endChunk h,charLen u t (by omega : r-1 < r)] at y
  exact (ite_eq_left m).symm.trans y

theorem exactRun {a n r d : Nat} (v : 0 < a) (h : 0 < r) (l : 0 < d) :
    Peak (Counter a n r d) (run a n r d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter a n r d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Legal a n r d m X := by
      obtain ⟨m,e,p⟩ := u j
      exact ⟨m,e,project h p⟩
    obtain ⟨X,p⟩ := compactPlay (menus h a n d) many
    have small (w : List Nat) : see r X w < d := by
      let i := lengthOf (w.getD (r-1) 0)
      obtain ⟨C,c,e⟩ := (p (i+1)).1 i (Nat.lt_succ_self _)
      change X i w < d
      rw [e]
      unfold clip
      split
      · exact c w
      exact l
    obtain ⟨f,o,c,g⟩ := Alphabet.infinite v r d (see r X) small
    exact (p (depths f (demand n r (depths f)-1)+1)).2
      ⟨f,o,Nat.lt_succ_self _,c,fun _ _ s _ b => g _ _ s b⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j w => Nat.le_of_not_ge (fun e => b ⟨j,e,w⟩)
  exact ⟨0,fun _ => 0,fun _ => l,fun ⟨_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

theorem fromRamsey {a n r d} (v : 0 < a) (h : 0 < r) (l : 0 < d) :
    Ramsey.run n r d ≤ run a n r d := by
  obtain ⟨C,c,z⟩ := (Ramsey.exactRun (n:=n) h l).1
  apply (exactRun (n:=n) v h l).2
  refine ⟨fun w => C (w.map lengthOf),fun _ => c _,?_⟩
  rintro ⟨f,o,k,b,t⟩
  apply z
  refine ⟨depths f,o.inc,k,b,?_⟩
  intro g p y
  obtain ⟨w,e⟩ := Classical.axiomOfChoice (fun i => any v (f (g i)))
  have eq : lengthOf ∘ w = depths f ∘ g :=
    funext (fun i => (spec (o.1 _) (e i)).1)
  have u : C ((chunk r w).map lengthOf) = b := t g w p y (fun i _ => e i)
  rwa [mapChunk,eq] at u

theorem extend {a k} {f : Nat → Frame} (h : 0 < k)
    (p : ∀ i, i < k → Fit a (f i)) (r : 0 < (f 0).length)
    (s : ∀ i, i+1 < k → width (f i) < (f (i+1)).length) :
    ∃ t, Tower a t ∧ Agree k t f := by
  let blank : Nat → Frame := fun m => List.replicate m [none]
  have len (m) : (blank m).length = m := List.length_replicate
  have wd (m) : width (blank m) = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show blank (m+1) = [none] :: blank m from List.replicate_succ,widthStep,ih]
      simp [Nat.add_comm]
  let t := fun i => if i < k then f i else blank (width (f (k-1)) + i + 1)
  have g : Agree k t f := fun _ l => ite_eq_left l
  refine ⟨t,⟨?_,by rw [g 0 h]; exact r,?_⟩,g⟩
  · intro i
    unfold t
    split
    · exact p _ ‹_›
    intro l e
    rw [(List.mem_replicate.mp e).2]
    simp [Valid]
  intro i
  by_cases e : i+1 < k
  · rw [g i (by omega),g _ e]
    exact s _ e
  unfold t
  rw [ite_eq_right e,len]
  split
  · rw [show k-1=i by omega]; omega
  rw [wd]
  omega

end Alphabet

theorem seventeenthLarge : 256 ≤ seventeenthEntry :=
  Nat.le_trans sixteenthLarge (Nat.le_of_lt seventeenthWins)

namespace PlotScale

theorem eighteenthJump : unit seventeenthEntry < eighteenthEntry := by
  have h := seventeenthLarge
  have p : 0 < seventeenthEntry := by omega
  exact Nat.lt_of_lt_of_le (Vectors.above _ (by omega : 4 ≤ seventeenthEntry))
    (Nat.le_trans (Ramsey.fromVector p (by omega : 2 ≤ seventeenthEntry))
      (Alphabet.fromRamsey p p p))

end PlotScale

theorem eighteenthWins : seventeenthEntry < eighteenthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 256) seventeenthLarge))
    PlotScale.eighteenthJump

end
end TreeColors

/- ColorLot.lean -/
/-! Exact counts of ordered independent samples, with replacement. -/
namespace TreeColors
open Classical
noncomputable section
namespace Lot

variable {A : Type}

def sum (s : List A) (f : A → Nat) := (s.map f).sum
def tally (D : List A) (p : A → Prop) := sum D (fun x => if p x then 1 else 0)
def mass (D : List A) : Nat → (List A → Prop) → Nat
  | 0,P => if P [] then 1 else 0
  | n+1,P => sum D (fun x => mass D n (fun l => P (x::l)))

theorem sumStep (x : A) (l) (f : A → Nat) : sum (x::l) f = f x + sum l f :=
  List.sum_cons

theorem sumMono {f g : A → Nat} (h : ∀ x, f x ≤ g x) (l) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => rw [sumStep,sumStep]; exact Nat.add_le_add (h x) ih

theorem sumAdd (f g : A → Nat) (l) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sumStep,sumStep,sumStep,ih]; omega

theorem sumMul (f : A → Nat) (l) (k : Nat) :
    sum l (fun x => f x * k) = sum l f * k := by
  induction l with
  | nil => change 0 = 0*k; rw [Nat.zero_mul]
  | cons x l ih => rw [sumStep,sumStep,ih,Nat.add_mul]

variable {D : List A} {P Q : List A → Prop}

theorem mono (u : ∀ l, P l → Q l) (n) : mass D n P ≤ mass D n Q := by
  induction n generalizing P Q with
  | zero => simp only [mass]; split <;> split <;> first | omega | contradiction | grind
  | succ n ih => rw [mass,mass]; exact sumMono (fun _ => ih (fun _ => u _)) _

theorem unionBound (D : List A) (n) (P Q : List A → Prop) :
    mass D n (fun s => P s ∨ Q s) ≤ mass D n P + mass D n Q := by
  induction n generalizing P Q with
  | zero => simp only [mass]; split <;> split <;> split <;> grind
  | succ n ih =>
    rw [mass,mass,mass,← sumAdd]
    exact sumMono (fun _ => ih _ _) _

theorem never (D : List A) (k) : mass D k (fun _ => False) = 0 := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass]
    simp only [ih]
    clear ih
    induction D with
    | nil => rfl
    | cons x l t => rw [sumStep,t]

theorem product (D : List A) (p : A → Prop) (k : Nat) :
    mass D k (fun l => ∀ x ∈ l, p x) = (tally D p)^k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass,Nat.pow_succ,Nat.mul_comm,tally,← sumMul]
    apply congrArg (sum D)
    funext x
    by_cases h : p x
    · rw [show (fun l => ∀ y ∈ x::l, p y) = (fun l => ∀ y ∈ l, p y) by
        funext; simp [h], ih,ite_eq_left h,Nat.one_mul]; rfl
    rw [show (fun l => ∀ y ∈ x::l, p y) = (fun _ : List A => False) by
      funext; simp [h],never,ite_eq_right h,Nat.zero_mul]

theorem total (D : List A) : tally D (fun _ => True) = D.length := by
  unfold tally
  induction D with
  | nil => rfl
  | cons x l ih => rw [sumStep,ih]; simp [Nat.add_comm]

theorem miss {x : A} (h : x ∈ D) : tally D (fun y => y ≠ x) < D.length := by
  induction D with
  | nil => cases h
  | cons y l ih =>
    unfold tally
    rw [sumStep,List.length_cons]
    by_cases p : y = x
    · rw [ite_eq_right (fun e => e p),Nat.zero_add]
      apply Nat.lt_succ_of_le
      rw [← total l]
      exact sumMono (fun _ => by simp; split <;> omega) _
    have v := ih ((List.mem_cons.mp h).resolve_left (Ne.symm p))
    unfold tally at v
    rw [ite_eq_left p,Nat.add_comm]
    exact Nat.succ_lt_succ v

def Incomplete (l s : List A) := ∃ x ∈ l, x ∉ s

theorem missed (D : List A) (k) :
    mass D k (Incomplete D) ≤ D.length*(D.length-1)^k := by
  suffices ∀ l : List A, l ⊆ D → mass D k (Incomplete l) ≤ l.length*(D.length-1)^k
    from this D (fun _ => id)
  intro l
  induction l with
  | nil =>
    intro _
    rw [show Incomplete ([] : List A) = (fun _ => False) by funext; simp [Incomplete],
      never,List.length_nil,Nat.zero_mul]; exact Nat.le_refl _
  | cons x l ih =>
    intro h
    have a := ih (fun _ e => h (List.mem_cons_of_mem _ e))
    let P := fun s : List A => ∀ y ∈ s, y ≠ x
    have b : mass D k P ≤ (D.length-1)^k := by
      unfold P
      rw [product]
      exact Nat.pow_le_pow_left (by have := miss (h List.mem_cons_self); omega) _
    have c : ∀ s, Incomplete (x::l) s → Incomplete l s ∨ P s := by
      rintro s ⟨y,o,no⟩
      rcases List.mem_cons.mp o with rfl|e
      · exact .inr (fun _ t r => no (r ▸ t))
      exact .inl ⟨y,e,no⟩
    rw [List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (mono c k) (Nat.le_trans (unionBound D k _ _) (Nat.add_le_add a b))

theorem decay (N k : Nat) : (N+1+k)*N^k ≤ (N+1)*(N+1)^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have u : (N+1+(k+1))*N ≤ (N+1+k)*(N+1) := by
      rw [← Nat.add_assoc,Nat.succ_mul,Nat.mul_succ]; omega
    have q := Nat.mul_le_mul_right (N^k) u
    have v := Nat.mul_le_mul_right (N+1) ih
    rw [Nat.mul_assoc,Nat.mul_comm N (N^k),Nat.mul_assoc,Nat.mul_comm (N+1) (N^k)] at q
    rw [Nat.mul_assoc,Nat.mul_assoc (N+1) _ (N+1)] at v
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.le_trans q v

end Lot

end
end TreeColors

/- ColorMass.lean -/
/-! The upper estimate uses complete coverage. The lower estimate
uses a single rare distinguishing event. No floating point arithmetic. -/
namespace TreeColors
open Classical
noncomputable section
namespace Lot


theorem half {A : Type} (D : List A) (p : 0 < D.length) {P}
    (e : ∀ l, P l → Incomplete D l) :
    let t := 2*D.length*D.length
    2*mass D t P ≤ D.length^t := by
  let N := D.length
  let t := 2*N*N
  have w := Nat.le_trans (mono e t) (missed D t)
  have g : (N+t)*(N-1)^t ≤ N*N^t := by
    have a := decay (N-1) t
    rwa [Nat.sub_add_cancel (show 1 ≤ N from p)] at a
  have r : t*(N-1)^t ≤ N*N^t :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) g
  have v : N*(2*(N*(N-1)^t)) = t*(N-1)^t := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm N 2]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 w)
  apply Nat.le_of_mul_le_mul_left _ p
  exact Nat.le_trans (Nat.le_of_eq v) r

theorem hits {y z N : Nat} (h : y+z = N) (t : Nat) :
    N*N^t ≤ N*y^t + t*z*N^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := Nat.mul_le_mul_right N ih
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc N (y^t),Nat.mul_assoc (t*z)] at a
    have d := Nat.mul_le_mul_left N
      (Nat.mul_le_mul_right z (Nat.pow_le_pow_left (by omega : y ≤ N) t))
    have m : N*(N^t*z) = z*(N^t*N) := by
      rw [Nat.mul_comm _ z,Nat.mul_left_comm,Nat.mul_comm N (N^t)]
    rw [m] at d
    have b : N*(y^t*N) = N*(y^t*y)+N*(y^t*z) := by
      rw [← h,Nat.mul_add,Nat.mul_add]
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul,Nat.add_mul]
    omega

theorem required {a z N t : Nat} (p : 0 < N) (e : a+z = N) (u : 2*a^t ≤ N^t) :
    N ≤ 2*t*z := by
  have w := hits e t
  have v := Nat.mul_le_mul_left N u
  rw [← Nat.mul_assoc,Nat.mul_comm N 2,Nat.mul_assoc] at v
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos p (n:=t))
  rw [Nat.mul_assoc 2 t,Nat.mul_assoc 2]
  omega

end Lot

end
end TreeColors

/- ColorSuite.lean -/
/-! A single test suite must separate every pair of different functions
computed by total controllers within the given description budget. -/
namespace TreeColors
open Classical
noncomputable section
namespace Suite
open Query Scan Machine Lot

def Allowed (n : Nat) (f : Tape → Bool) := ∃ b, Size n b ∧ Computes n b f
def EnoughBits (n k : Nat) := ∀ f, Allowed n f → Uniform f k
def horizon (n : Nat) := minimum (EnoughBits n)

def front (b : Bool) (x : Tape) : Tape
  | 0 => b
  | i+1 => x i

def inputs : Nat → List Tape
  | 0 => [Blank]
  | k+1 => (inputs k).map (front false) ++ (inputs k).map (front true)

def Bad (n : Nat) (l : List Tape) :=
  ∃ f g, Allowed n f ∧ Allowed n g ∧ f ≠ g ∧ ∀ x ∈ l, f x = g x

def Enough (n t : Nat) :=
  let D := inputs (horizon n)
  2 * mass D t (Bad n) ≤ D.length ^ t

def needed (n : Nat) := minimum (Enough n)

end Suite

def nineteenthEntry := Suite.needed eighteenthEntry

namespace Suite
open Query Scan Machine Lot

theorem uniformBox {n b f} (t : Computes n b f) : ∃ k, Uniform f k := by
  apply uniform
  obtain ⟨s,_,w⟩ := t
  intro x
  obtain ⟨k,e⟩ := pointwise (w x)
  exact ⟨k,fun y h => uniqueWalk (e y h) (w y)⟩

theorem computesUnique {n b f g} (a : Computes n b f) (z : Computes n b g) :
    f = g := by
  obtain ⟨s,p,e⟩ := a
  obtain ⟨t,q,d⟩ := z
  obtain rfl := Machine.unique p q
  exact funext (fun x => uniqueWalk (e x) (d x))

theorem universal (n) : EnoughBits n (horizon n) := by
  let L := Machine.pool n
  let B := L.flatMap (fun p => L.flatMap (fun e =>
    L.flatMap (fun q => L.map (Box.mk p e q))))
  let P := fun b k => ∃ f, Computes n b f ∧ k = minimum (Uniform f)
  have single (b i j) : P b i → P b j → i = j := by
    rintro ⟨f,p,rfl⟩ ⟨g,q,rfl⟩
    rw [computesUnique p q]
  obtain ⟨m,u⟩ := boundOn B P single
  suffices EnoughBits n m from (minimumSpec (P:=EnoughBits n) ⟨m,this⟩).1
  rintro f ⟨b,⟨a,c⟩,v⟩
  have t : b ∈ B :=
    List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩
  have r := u b t _ ⟨f,v,rfl⟩
  exact fun x y e => (minimumSpec (uniformBox v)).1 x y (fun i g => e i (Nat.lt_of_lt_of_le g r))

theorem length (k) : (inputs k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [inputs,List.length_append,List.length_map,List.length_map,ih,
      Nat.pow_succ,Nat.mul_two]

theorem sampleOf (k) (x : Tape) : ∃ y ∈ inputs k, Agree k x y := by
  induction k generalizing x with
  | zero => exact ⟨_,List.mem_cons_self,fun _ p => False.elim (Nat.not_lt_zero _ p)⟩
  | succ k ih =>
    obtain ⟨y,h,e⟩ := ih (fun i => x (i+1))
    refine ⟨front (x 0) y,?_,?_⟩
    · rw [inputs]
      cases x 0
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨y,h,rfl⟩)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨y,h,rfl⟩)
    rintro (_|i) p
    · rfl
    exact e _ (Nat.lt_of_succ_lt_succ p)

theorem success (n) : Enough n (needed n) ∧ ∀ t, Enough n t → needed n ≤ t := by
  apply minimumSpec
  let D := inputs (horizon n)
  have p : 0 < D.length := by unfold D; rw [length]; exact Nat.pow_pos (by decide)
  refine ⟨_,half D p ?_⟩
  rintro l ⟨f,g,a,b,h,t⟩
  apply Classical.byContradiction
  intro q
  apply h
  funext x
  obtain ⟨y,d,z⟩ := sampleOf (horizon n) x
  have m : y ∈ l := Classical.byContradiction (fun e => q ⟨y,d,e⟩)
  exact (universal n _ a _ _ z).trans ((t y m).trans (universal n _ b _ _ z).symm)

end Suite

end
end TreeColors

/- ColorRare.lean -/
/-! One rare prefix imposes a lower bound on all simultaneous tests. -/
namespace TreeColors
open Classical
noncomputable section
namespace Suite
open Query Scan Machine Lot

theorem splitCount (D : List Tape) (f : Tape → Bool) :
    tally D (fun x => f x = true) + tally D (fun x => f x = false) = D.length := by
  induction D with
  | nil => rfl
  | cons x l ih =>
    unfold tally at *
    rw [sumStep,sumStep,List.length_cons]
    cases h : f x <;> simp [h] at ih ⊢ <;> omega

theorem advance (k i : Nat) (x : Tape) (b) :
    seen (front b x) (i+1) k = seen x i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [seen,seen,ih]; rfl

theorem tallyDouble {A : Type} (l r : List A) (p : A → Prop) :
    tally (l++r) p = tally l p + tally r p := by
  simp [tally,sum]

theorem tallyMap {A B : Type} (l : List A) (f : A → B) (p : B → Prop) :
    tally (l.map f) p = tally l (fun i => p (f i)) := by
  simp [tally,sum,Function.comp_def]

theorem impossible {A : Type} (l : List A) : tally l (fun _ => False) = 0 := by
  unfold tally
  induction l with
  | nil => rfl
  | cons x l ih => rw [sumStep,ih]; simp

theorem rare {k m : Nat} (h : m ≤ k) :
    tally (inputs k) (fun x => seen x 0 m = false) = 2^(k-m) := by
  induction m generalizing k with
  | zero =>
    simpa only [seen,Nat.sub_zero] using (total (inputs k)).trans (length k)
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [inputs,tallyDouble,tallyMap,tallyMap]
      have left : (fun x => seen (front false x) 0 (m+1) = false) =
          (fun x => seen x 0 m = false) := by
        funext x
        rw [seen,advance m 0]
        rfl
      have right : (fun x => seen (front true x) 0 (m+1) = false) =
          (fun _ : Tape => False) := by
        funext x
        simp [seen,front]
      rw [left,right,impossible,ih (by omega),Nat.add_zero,Nat.succ_sub_succ]

theorem yes {n} (h : 3 ≤ n) : Allowed n (fun _ => true) := by
  let b : Box := ⟨.zero,.zero,.zero,.inc .zero⟩
  exact ⟨b,⟨Nat.le_trans (by decide : 2 ≤ 3) h,h⟩,0,.lit,fun _ => .on (.up .lit)⟩

theorem need {n w} (h : 3 ≤ n) (f : Allowed n (fun x => seen x 0 w)) :
    2^w ≤ 2*needed n := by
  let D := inputs (horizon n)
  let P := fun x => seen x 0 w = true
  have le : w ≤ horizon n :=
    (optimalOR w).2 _ ⟨_,tableOK (universal n _ f),tableHeight _ _⟩
  have hit : mass D (needed n) (fun l => ∀ x ∈ l, P x) ≤ mass D (needed n) (Bad n) := by
    apply Lot.mono
    intro l e
    exact ⟨_,_,f,yes h,fun r => by have := congrFun r Blank; simp [onBlank] at this,e⟩
  rw [product] at hit
  let z := 2^(horizon n - w)
  have q : tally D P + z = D.length := by
    unfold z D P
    rw [← rare le]
    exact splitCount _ _
  have p : D.length = 2^w * z := by
    unfold D z
    rw [length,← Nat.pow_add,Nat.add_sub_of_le le]
  have t : 0 < D.length := by unfold D; rw [length]; exact Nat.pow_pos (by decide)
  have j := required t q (Nat.le_trans (Nat.mul_le_mul_left 2 hit) (success n).1)
  rw [p] at j
  exact Nat.le_of_mul_le_mul_right j (Nat.pow_pos (by decide))

theorem lower {n} (h : 64 ≤ n) :
    let s := Machine.best n
    2^(repeatOp PlotScale.unit s s + 1) ≤ needed n := by
  have p : 2 ≤ n := by omega
  obtain ⟨a,b,x,e⟩ := (bestSpec p).1
  have t : n < Machine.best n :=
    exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx
  have y := need (by omega : 3 ≤ n)
    ⟨device a b,⟨x,Nat.le_trans overhead h⟩,window (by omega) e⟩
  rw [Nat.pow_succ,Nat.mul_comm 2 (needed n)] at y
  exact Nat.le_of_mul_le_mul_right y (by decide : 0 < 2)

end Suite

theorem eighteenthLarge : 256 ≤ eighteenthEntry :=
  Nat.le_trans seventeenthLarge (Nat.le_of_lt eighteenthWins)

namespace PlotScale

theorem nineteenthJump : repeatOp unit (Machine.best eighteenthEntry) eighteenthEntry < nineteenthEntry := by
  have h := eighteenthLarge
  have t : eighteenthEntry < Machine.best eighteenthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < eighteenthEntry by omega) .vx
  have r := iterMono (by omega : 4 ≤ eighteenthEntry) (Nat.le_of_lt t) (Machine.best eighteenthEntry)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans r (Nat.le_succ _)) Nat.lt_two_pow_self)
    (Suite.lower (by omega : 64 ≤ eighteenthEntry))

end PlotScale

theorem nineteenthWins : eighteenthEntry < nineteenthEntry := by
  have h := eighteenthLarge
  have t : eighteenthEntry < Machine.best eighteenthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < eighteenthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega : 4 ≤ eighteenthEntry)
    (by omega : 0 < Machine.best eighteenthEntry)) PlotScale.nineteenthJump

end
end TreeColors

/- ColorIdeals.lean -/
/-! Polynomials over the two-element field. A coefficient function
is a polynomial when its support is finite. Ideal membership is the
closure under binary sums and arbitrary monomial multiples. -/
namespace TreeColors
open Classical
noncomputable section
namespace Ideals
open Vectors

abbrev Poly (d : Nat) := Vec d → Bool
variable {d : Nat}

def add (p q : Poly d) : Poly d := fun u => xor (p u) (q u)
def plus (a b : Vec d) : Vec d := fun i => a i + b i
def gap (b a : Vec d) : Vec d := fun i => b i - a i
def shift (a : Vec d) (p : Poly d) : Poly d :=
  fun u => if Fits a u then p (gap u a) else false

inductive Span (G : Poly d → Prop) : Poly d → Prop
  | nil : Span G (fun _ => false)
  | gen {p} : G p → Span G p
  | sum {p q} : Span G p → Span G q → Span G (add p q)
  | mul {p} (a : Vec d) : Span G p → Span G (shift a p)

def Small (b : Nat) (p : Poly d) := ∀ u, p u = true → Box b u
def Past (f : Nat → Poly d) (i : Nat) (p : Poly d) := ∃ j < i, f j = p
def Chain (d n k : Nat) (f : Nat → Poly d) :=
  ∀ i, i < k → Small (n+i) (f i) ∧ ¬Span (Past f i) (f i)
def run (d n : Nat) := peak (fun k => ∃ f, Chain d n k f)

end Ideals

def twentiethEntry := Ideals.run nineteenthEntry nineteenthEntry

namespace Ideals
open Vectors

variable {d : Nat} {x y z : Vec d} {p q : Poly d}

def Before (x y : Vec d) :=
  ∃ i, x i < y i ∧ ∀ j, i.val < j.val → x j = y j

theorem trans (a : Before x y) (b : Before y z) : Before x z := by
  obtain ⟨i,s,u⟩ := a
  obtain ⟨j,t,v⟩ := b
  by_cases e : i.val = j.val
  · obtain rfl := Fin.ext e
    exact ⟨i,Nat.lt_trans s t,fun k l => (u k l).trans (v k l)⟩
  by_cases w : i.val < j.val
  · exact ⟨j,by rw [u _ w]; exact t,fun k l => (u k (by omega)).trans (v k l)⟩
  exact ⟨i,by rw [← v i (by omega)]; exact s,fun k l => (u k l).trans (v k (by omega))⟩

theorem trichotomy (x y : Vec d) : x = y ∨ Before x y ∨ Before y x := by
  by_cases t : x = y
  · exact .inl t
  let P := fun i => ∃ h : i < d, x ⟨i,h⟩ ≠ y ⟨i,h⟩
  have u : ∃ i, P i := by
    obtain ⟨i,a⟩ := Classical.not_forall.mp (fun h => t (funext h))
    exact ⟨_,i.isLt,a⟩
  obtain ⟨⟨h,e⟩,v⟩ := hasPeak (P:=P) (b:=d) (fun i ⟨g,_⟩ => Nat.le_of_lt g) u
  let i : Fin d := ⟨peak P,h⟩
  have z (j : Fin d) (l : i.val < j.val) : x j = y j :=
    Classical.byContradiction (fun a => Nat.not_le_of_lt l (v _ ⟨j.isLt,a⟩))
  change x i ≠ y i at e
  by_cases k : x i < y i
  · exact .inr (.inl ⟨i,k,z⟩)
  exact .inr (.inr ⟨i,by omega,fun j l => (z j l).symm⟩)

def coords (x : Vec d) : Rate := fun i => if h : i < d then x ⟨i,h⟩ else 0

theorem well (d : Nat) : WellFounded (@Before d) := by
  have map {x y : Vec d} (h : Before x y) : Reactor.Lower d (coords x) (coords y) := by
    obtain ⟨i,l,e⟩ := h
    refine ⟨i.val,i.isLt,by simpa [coords] using l,?_⟩
    intro j t u
    simp [coords,u,e ⟨j,u⟩ t]
  have key (v) (a : Acc (Reactor.Lower d) v) : ∀ x : Vec d, coords x = v → Acc Before x := by
    induction a with
    | intro v _ ih =>
      rintro x rfl
      exact .intro _ fun y g => ih _ (map g) y rfl
  exact ⟨fun x => key _ ((Reactor.well d).apply _) x rfl⟩

def Lead (p : Poly d) (x : Vec d) :=
  p x = true ∧ ∀ z, p z = true → z = x ∨ Before z x
def Bounded (p : Poly d) := ∃ b, Small b p

theorem leadList (l : List (Vec d)) (p : Poly d) :
    (∀ x ∈ l, p x = false) ∨
      ∃ x, p x = true ∧ ∀ z ∈ l, p z = true → z = x ∨ Before z x := by
  induction l with
  | nil => exact .inl (by simp)
  | cons a l ih =>
    cases e : p a with
    | false =>
      rcases ih with t|⟨x,h,t⟩
      · exact .inl (by simp [e]; exact t)
      right
      refine ⟨x,h,?_⟩
      intro z m g
      rcases List.mem_cons.mp m with rfl|w
      · simp [e] at g
      exact t _ w g
    | true =>
      right
      rcases ih with t|⟨x,h,t⟩
      · refine ⟨a,e,?_⟩
        intro z m g
        rcases List.mem_cons.mp m with rfl|w
        · exact .inl rfl
        simp [t _ w] at g
      by_cases u : a = x ∨ Before a x
      · refine ⟨x,h,?_⟩
        intro z m g
        rcases List.mem_cons.mp m with rfl|w
        · exact u
        exact t _ w g
      have r := (trichotomy a x).resolve_left (fun v => u (.inl v))
      have b := r.resolve_left (fun v => u (.inr v))
      refine ⟨a,e,?_⟩
      intro z m g
      rcases List.mem_cons.mp m with rfl|w
      · exact .inl rfl
      rcases t _ w g with rfl|l
      · exact .inr b
      exact .inr (trans l b)

theorem leading {G} (r : Bounded p) (h : ¬ Span G p) : ∃ x, Lead p x := by
  obtain ⟨b,u⟩ := r
  obtain ⟨V,e⟩ := boxes d b
  rcases leadList V p with t|⟨x,g,t⟩
  · have eq : p = fun _ => false := by
      funext v
      cases z : p v with
      | false => rfl
      | true => exact (z.symm.trans (t v (e v (u v z))))
    exact False.elim (h (eq.symm ▸ Span.nil))
  exact ⟨x,g,fun z v => t z (e z (u z v)) v⟩

theorem shifted {a : Vec d} (h : Lead p x) : Lead (shift a p) (plus a x) := by
  constructor
  · have w : Fits a (plus a x) := fun i => Nat.le_add_right _ _
    have eq : gap (plus a x) a = x := funext (fun _ => Nat.add_sub_cancel_left ..)
    rw [shift,ite_eq_left w,eq,h.1]
  intro z e
  unfold shift at e
  split at e
  next u =>
    rcases h.2 _ e with q|⟨i,l,v⟩
    · left
      funext j
      have r := congrFun q j
      have := u j
      unfold gap at r
      unfold plus
      omega
    right
    refine ⟨i,?_,?_⟩
    · unfold gap at l
      unfold plus
      omega
    intro j t
    have g := v _ t
    have := u j
    unfold gap at g
    unfold plus
    omega
  contradiction

theorem support (h : add p q x = true) : p x = true ∨ q x = true := by
  unfold add at h
  cases e : p x <;> cases v : q x <;> simp_all

theorem cancel (a : Lead p x) (b : Lead q x) (g : Lead (add p q) y) : Before y x := by
  have h : y ≠ x := by
    rintro rfl
    have t := g.1
    rw [add,a.1,b.1] at t
    contradiction
  rcases support g.1 with v|v
  · exact (a.2 _ v).resolve_left h
  exact (b.2 _ v).resolve_left h

theorem boundVec (a : Vec d) : ∃ b, Box b a := by
  obtain ⟨b,h⟩ := Machine.boundOn (List.finRange d) (fun i j => a i = j)
    (fun _ _ _ p q => p.symm.trans q)
  exact ⟨b,fun i => h i (List.mem_finRange i) _ rfl⟩

theorem finiteSpan {G} (h : ∀ p, G p → Bounded p) (t : Span G p) : Bounded p := by
  induction t with
  | nil => exact ⟨0,fun _ e => by contradiction⟩
  | gen b => exact h _ b
  | sum _ _ l r =>
    obtain ⟨a,x⟩ := l
    obtain ⟨b,y⟩ := r
    refine ⟨a+b,?_⟩
    intro z e i
    rcases support e with g|g
    · exact Nat.le_trans (x z g i) (Nat.le_add_right ..)
    exact Nat.le_trans (y z g i) (Nat.le_add_left ..)
  | mul a _ u =>
    obtain ⟨t,k⟩ := boundVec a
    obtain ⟨b,l⟩ := u
    refine ⟨b+t,?_⟩
    intro z e i
    unfold shift at e
    split at e
    · have y := l _ e i
      have := k i
      unfold gap at y
      omega
    contradiction

theorem liftSpan {G H} (s : ∀ p, G p → H p) (t : Span G p) : Span H p := by
  induction t with
  | nil => exact .nil
  | gen h => exact .gen (s _ h)
  | sum _ _ a b => exact .sum a b
  | mul v _ a => exact .mul v a

theorem recover {G} (g : Span G (add p q)) (t : Span G q) : Span G p := by
  have e : add (add p q) q = p := by
    funext x
    unfold add
    cases p x <;> cases q x <;> rfl
  exact e ▸ Span.sum g t

end Ideals

end
end TreeColors

/- ColorHilbert.lean -/
/-! A least possible leading exponent at each strict extension
cannot be divisible by an earlier leading exponent. -/
namespace TreeColors
open Classical
noncomputable section
namespace Ideals
open Vectors

variable {d : Nat} {f : Nat → Poly d} {i j : Nat}

def Added (f : Nat → Poly d) (i : Nat) (x : Vec d) :=
  ∃ p, Span (Past f (i+1)) p ∧ ¬Span (Past f i) p ∧ Lead p x

theorem least (P : Vec d → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, Before y x → ¬P y := by
  obtain ⟨x,e⟩ := h
  induction x using (well d).induction with
  | h x ih =>
    by_cases g : ∃ y, Before y x ∧ P y
    · obtain ⟨y,a,b⟩ := g
      exact ih y a b
    exact ⟨x,e,fun y l t => g ⟨y,l,t⟩⟩

theorem incompatible {x y : Vec d} (b : ∀ p, Past f (j+1) p → Bounded p)
    (l : i < j) (e : Added f i x) (g : Added f j y)
    (m : ∀ z, Before z y → ¬Added f j z) : ¬Fits x y := by
  intro h
  obtain ⟨p,u,_,a⟩ := e
  obtain ⟨q,v,r,s⟩ := g
  have up : Span (Past f j) p :=
    liftSpan (fun _ ⟨k,w,t⟩ => ⟨k,by omega,t⟩) u
  let t := shift (gap y x) p
  have w : Span (Past f j) t := .mul _ up
  have mt : Span (Past f (j+1)) t :=
    liftSpan (fun _ ⟨k,w,t⟩ => ⟨k,by omega,t⟩) w
  have lt : Lead t y := by
    have z : plus (gap y x) x = y := funext (fun i => Nat.sub_add_cancel (h i))
    have u := shifted (a:=gap y x) a
    rw [z] at u
    exact u
  have n : ¬ Span (Past f j) (add q t) := fun z => r (recover z w)
  have z := Span.sum v mt
  obtain ⟨u,d⟩ := leading (finiteSpan b z) n
  exact m u (cancel s lt d) ⟨_,z,n,d⟩

theorem stabilizes {f : Nat → Poly d} (b : ∀ i, Bounded (f i)) :
    ∃ i, Span (Past f i) (f i) := by
  apply Classical.byContradiction
  intro h
  have t (i) : ∃ x, Added f i x := by
    have z : ¬Span (Past f i) (f i) := fun e => h ⟨i,e⟩
    obtain ⟨x,r⟩ := leading (b i) z
    exact ⟨x,_,.gen ⟨i,Nat.lt_succ_self _,rfl⟩,z,r⟩
  obtain ⟨g,m⟩ := Classical.axiomOfChoice (fun i => least _ (t i))
  obtain ⟨i,j,l,e⟩ := dickson d g
  exact incompatible (f:=f) (j:=j) (fun _ ⟨k,_,v⟩ => v ▸ b k) l (m i).1 (m j).1 (m j).2 e

theorem finiteBasis (G : Poly d → Prop) (h : ∀ p, G p → Bounded p) :
    ∃ l : List (Poly d), (∀ p ∈ l, G p) ∧
      ∀ p, G p → Span (fun q => q ∈ l) p := by
  apply Classical.byContradiction
  intro t
  let L := {s : List (Poly d) // ∀ p ∈ s, G p}
  have next (s : L) : ∃ p, G p ∧ ¬ Span (fun q => q ∈ s.val) p := by
    apply Classical.byContradiction
    intro m
    exact t ⟨s.val,s.property,fun p e => Classical.byContradiction (fun b => m ⟨p,e,b⟩)⟩
  let new := fun s => choose (next s)
  let grow := fun s : L => (⟨new s :: s.val,by
    intro p r
    rcases List.mem_cons.mp r with rfl|z
    · exact (choose_spec (next s)).1
    exact s.property _ z⟩ : L)
  let z : Nat → L := Nat.rec ⟨[],by simp⟩ (fun _ s => grow s)
  let f := fun i => new (z i)
  have cover {j i} (e : j < i) : f j ∈ (z i).val := by
    induction e with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  obtain ⟨i,w⟩ := stabilizes (f:=f) (fun j => h _ (choose_spec (next (z j))).1)
  apply (choose_spec (next (z i))).2
  refine liftSpan ?_ w
  rintro _ ⟨j,p,rfl⟩
  exact cover p

def mask (l : List (Vec d)) (p : Poly d) : Poly d :=
  fun v => if v ∈ l then p v else false

theorem masks (l : List (Vec d)) :
    ∃ L : List (Poly d), ∀ p, mask l p ∈ L := by
  induction l with
  | nil => exact ⟨[fun _ => false],fun _ => List.mem_singleton.mpr (funext (fun _ => by simp [mask]))⟩
  | cons a l ih =>
    obtain ⟨L,h⟩ := ih
    let set := fun (p : Poly d) b v => if v = a then b else p v
    refine ⟨L.flatMap (fun p => [set p true,set p false]),?_⟩
    intro p
    have e : mask (a::l) p = set (mask l p) (p a) := by
      funext v
      by_cases c : v = a <;> simp [mask,set,c]
    rw [e]
    exact List.mem_flatMap.mpr ⟨_,h p,by cases p a <;> simp⟩

theorem menus (d n) : Menus (Chain d n) := by
  constructor
  · intro k m f g a e r i l
    obtain ⟨s,t⟩ := r i (by omega)
    rw [← e i l]
    exact ⟨s,fun b => t (liftSpan (fun _ ⟨j,w,u⟩ => ⟨j,w,(e j (by omega)).trans u⟩) b)⟩
  intro i
  obtain ⟨l,h⟩ := boxes d (n+i)
  obtain ⟨L,u⟩ := masks l
  refine ⟨L,?_⟩
  intro k f a p
  have e : mask l (f i) = f i := by
    funext v
    unfold mask
    split
    · rfl
    next z =>
      cases y : f i v with
      | false => rfl
      | true => exact False.elim (z (h _ ((p _ a).1 v y)))
  exact e ▸ u (f i)

theorem exactRun (d n : Nat) :
    Peak (fun k => ∃ f, Chain d n k f) (run d n) := by
  apply finitePlay (menus d n) ⟨default,fun _ h => by omega⟩
  intro f h
  have g (i) := h (i+1) i (Nat.lt_succ_self i)
  obtain ⟨i,e⟩ := stabilizes (f:=f) (fun j => ⟨_,(g j).1⟩)
  exact (g i).2 e

def lone (x : Vec d) : Poly d := fun y => decide (y = x)

theorem divisor {x : Nat → Vec d} {p : Poly d} {m}
    (h : Span (Past (lone ∘ x) m) p) {y} (w : p y = true) :
    ∃ j < m, Fits (x j) y := by
  induction h generalizing y with
  | nil => contradiction
  | gen a =>
    obtain ⟨j,b,rfl⟩ := a
    obtain rfl : y = x j := of_decide_eq_true w
    exact ⟨_,b,fun _ => Nat.le_refl _⟩
  | sum _ _ a b => exact (support w).elim a b
  | mul v _ ih =>
    unfold shift at w
    split at w
    · obtain ⟨j,t,u⟩ := ih w
      exact ⟨j,t,fun i => Nat.le_trans (u i) (Nat.sub_le ..)⟩
    contradiction

theorem fromVectors (d n) : Vectors.run d n ≤ run d n := by
  obtain ⟨x,a,b⟩ := (Vectors.exactRun d n).1
  apply (exactRun d n).2
  refine ⟨lone ∘ x,?_⟩
  intro i v
  constructor
  · intro y e
    obtain rfl : y = x i := of_decide_eq_true e
    exact a i v
  intro g
  obtain ⟨j,t,l⟩ := divisor g (y:=x i) (decide_eq_true rfl)
  exact b j i t v l

end Ideals

theorem nineteenthLarge : 256 ≤ nineteenthEntry :=
  Nat.le_trans eighteenthLarge (Nat.le_of_lt nineteenthWins)

namespace PlotScale

theorem twentiethJump : unit nineteenthEntry < twentiethEntry :=
  Nat.lt_of_lt_of_le (Vectors.above _ (Nat.le_trans (by decide : 4 ≤ 256) nineteenthLarge))
    (Ideals.fromVectors _ _)

end PlotScale

theorem twentiethWins : nineteenthEntry < twentiethEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 256) nineteenthLarge))
    PlotScale.twentiethJump

end
end TreeColors

/- ColorWire.lean -/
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

/- ColorIndex.lean -/
/-! A counting proof for the one-way index problem, with explicit
constants. It also applies to masks containing more than one position. -/
namespace TreeColors
open Classical
noncomputable section
namespace Wire
open Query Suite Lot

def decode (E : Writer) (D : Reader) (x : Tape) (s i : Nat) : Bool :=
  D s (E s x) (One i)

theorem perMessage (s b m) (E : Writer) (D : Reader) (v : ∀ x, E s x < 2^b) :
    sum (inputs m) (fun x => 2^matchesAt m x (decode E D x s)) ≤ 2^b*3^m := by
  let p := fun x j => 2^matchesAt m x (fun i => D s j (One i))
  have t := sumMono (fun x => term (List.mem_range.mpr (v x)) (p x)) (inputs m)
  apply Nat.le_trans t
  rw [swap]
  have e : (fun j => sum (inputs m) (fun x => p x j)) = (fun _ : Nat => 3^m) :=
    funext (fun _ => allVotes _ _)
  rw [e,const,List.length_range]
  exact Nat.le_refl _

theorem perInput {K k x E D}
    (p : ∀ i, i < 8*k → 7*K ≤ 8*tally (List.range K) (fun s => decode E D x s i = x i)) :
    K*2^(7*k) ≤ sum (List.range K) (fun s => 2^matchesAt (8*k) x (decode E D x s)) := by
  have r := expected (List.range K) (8*k) x (decode E D x) (by rw [List.length_range]; exact p)
  rw [List.length_range] at r
  have q : 7*K*(8*k) = 8*(K*(7*k)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (7*K) 8, Nat.mul_comm 7 K]
    simp only [Nat.mul_assoc]
  rw [q] at r
  have u := Nat.le_of_mul_le_mul_left r (by decide : 0 < 8)
  have t := convex (List.range K) (fun s => matchesAt (8*k) x (decode E D x s))
    (b:=7*k) (by rw [List.length_range]; exact u)
  rwa [List.length_range] at t

theorem index {K b k} {E : Writer} {D : Reader} (h : 0 < K) (v : ∀ s x, E s x < 2^b)
    (p : ∀ x i, i < 8*k → 7*K ≤ 8*tally (List.range K) (fun s => decode E D x s i = x i)) :
    2*k ≤ b := by
  let m := 8*k
  have a := sumMono (fun x => perInput (p x)) (inputs m)
  rw [const,Suite.length,swap] at a
  have r := sumMono (fun s => perMessage s b m E D (v s)) (List.range K)
  rw [const,List.length_range] at r
  have t := Nat.le_trans a r
  rw [Nat.mul_left_comm (2^m) K] at t
  have cap := Nat.le_of_mul_le_mul_left t h
  have g : 2^(2*k) * 3^m ≤ 2^m * 2^(7*k) := by
    unfold m
    rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide : 2^2*3^8 ≤ 2^8*2^7) k
  have eq := Nat.le_of_mul_le_mul_right (Nat.le_trans g cap) (Nat.pow_pos (by decide : 0 < 3))
  exact Nat.le_of_not_lt (fun u => Nat.not_lt_of_le eq (Nat.pow_lt_pow_right (by decide) u))

theorem point {i j w} (x : Tape) (h : i ≤ j) (l : j < i+w) :
    Scan.seen (masked x (One j)) i w = x j := by
  cases e : x j with
  | false =>
    have a : masked x (One j) = Blank := by
      funext u
      by_cases t : j = u
      · subst u; simp [masked,e,Blank]
      simp [masked,Query.One,t,Blank]
    rw [a,Scan.onBlank]
  | true =>
    have a : masked x (One j) = One j := by
      funext u
      by_cases t : j = u
      · subst u; simp [masked,e]
      simp [masked,Query.One,t]
    rw [a,Scan.onOne _ _ _ h l]

theorem cost {w b k} (s : Works (fun x => Scan.seen x 0 w) b)
    (a : 8*k ≤ w) : 2*k ≤ b := by
  obtain ⟨K,h,E,D,v,t⟩ := s
  apply index (D:=D) h v
  intro x i l
  have e := t x (One i)
  dsimp only at e
  rw [point x (Nat.zero_le i) (by omega : i < 0+w)] at e
  exact e

open PlotScale

theorem compare {a b : Nat} (ha : 4 ≤ a) (e : 8*a ≤ b) (r x : Nat) (p : 1 ≤ x) :
    8 * arrows a r x ≤ arrows b r x := by
  induction r generalizing x with
  | zero =>
    change 8 * (a*x) ≤ b*x
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ e
  | succ r ih =>
    cases x with
    | zero => omega
    | succ x =>
      have l : 1 ≤ arrows a (r+1) x := by
        cases x with
        | zero => exact Nat.le_refl _
        | succ x =>
          exact Nat.le_trans (Nat.succ_pos x) (Nat.le_of_lt ((vertical (by omega : 2 ≤ a) (r+1)).2 _ (Nat.succ_pos _)))
      exact Nat.le_trans (ih _ l)
        (Ramsey.weak (vertical (by omega : 2 ≤ b) r).1
          (bases (by omega : 2 ≤ a) (by omega : a ≤ b) (r+1) _ _ (Nat.le_refl x)))

theorem separated {a b : Nat} (h : 4 ≤ a) (e : 8*a ≤ b) (t : Nat) :
    8 * repeatOp unit t a ≤ repeatOp unit t b := by
  induction t with
  | zero => exact e
  | succ i ih =>
    have x := iterBound h i
    have u : repeatOp unit i a ≤ repeatOp unit i b := by omega
    have r := compare x ih (repeatOp unit i a - 2) _ (by omega : 1 ≤ repeatOp unit i a)
    have v := iterBound (show 4 ≤ b by omega) i
    exact Nat.le_trans r (Nat.le_trans (Ramsey.weak (vertical (by omega : 2 ≤ repeatOp unit i b)
      (repeatOp unit i a - 2)).1 u) (levels (by omega : 2 ≤ repeatOp unit i b)
      (Nat.sub_le_sub_right u 2) _))

theorem lower {n} (h : 64 ≤ n) :
    repeatOp unit (Machine.best n) n < bits n := by
  have p : 2 ≤ n := by omega
  obtain ⟨a,b,w,e⟩ := (Machine.bestSpec p).1
  have r : n*n ≤ Machine.best n := (Machine.bestSpec p).2 _
    ⟨.zero,.mul .x .x,show 1+3 ≤ n by omega,.product .vx .vx⟩
  have v : 8*n ≤ Machine.best n := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 8 ≤ n)) r
  have m : 4 ≤ Machine.best n := by omega
  have u := (best n).1 _ ⟨Scan.device a b,⟨w,Nat.le_trans Scan.overhead h⟩,Scan.window m e⟩
  have t := separated (by omega : 4 ≤ n) v (Machine.best n)
  have z := cost (k:=repeatOp unit (Machine.best n) n) u (Nat.le_trans t (Nat.le_add_right _ 2))
  have l := iterBound (by omega : 4 ≤ n) (Machine.best n)
  omega

end Wire

theorem twentiethLarge : 256 ≤ twentiethEntry :=
  Nat.le_trans nineteenthLarge (Nat.le_of_lt twentiethWins)

namespace PlotScale

theorem twentyFirstJump : repeatOp unit (Machine.best twentiethEntry) twentiethEntry < twentyFirstEntry :=
  Wire.lower (Nat.le_trans (by decide : 64 ≤ 256) twentiethLarge)

end PlotScale

theorem twentyFirstWins : twentiethEntry < twentyFirstEntry := by
  have h := twentiethLarge
  have t : twentiethEntry < Machine.best twentiethEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < twentiethEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega : 4 ≤ twentiethEntry)
    (by omega : 0 < Machine.best twentiethEntry)) PlotScale.twentyFirstJump

end
end TreeColors

/- ColorStair.lean -/
/-! Containment in the opposite direction for arbitrary monomial ideals.
An exponent vector belongs when it lies above one of the generators. -/
namespace TreeColors
open Classical
noncomputable section
namespace Stair
open Vectors

abbrev Basis (d : Nat) := List (Vec d)

def Contains {d} (u v : Basis d) :=
  ∀ y ∈ v, ∃ x ∈ u, Fits x y

def Small {d} (t : Nat) (u : Basis d) :=
  u ≠ [] ∧ u.length ≤ t ∧ ∀ x ∈ u, Box t x

def run (d n : Nat) := record (@Contains d) (fun i => Small (n+i))

end Stair

def twentySecondEntry := Stair.run twentyFirstEntry twentyFirstEntry

namespace Stair
open Vectors

/-- A zero upper endpoint denotes an unbounded axis. Positive endpoints
are excluded. A finite union of these boxes describes the complement. -/
def below (a b : Nat) := b = 0 ∨ (0 < a ∧ a ≤ b)
def nested {d} (a b : Vec d) := ∀ i, below (a i) (b i)
def inside {d} (x a : Vec d) := ∀ i, a i = 0 ∨ x i < a i

theorem axes : Inevitable below := by
  intro x
  by_cases h : ∃ j, 0 < j ∧ x j = 0
  · obtain ⟨j,l,e⟩ := h
    exact ⟨0,j,l,.inl e⟩
  obtain ⟨i,j,l,e⟩ := naturalOrder (fun i => x (i+1))
  exact ⟨i+1,j+1,Nat.succ_lt_succ l,.inr
    ⟨Nat.pos_of_ne_zero (fun z => h ⟨_,Nat.succ_pos i,z⟩),e⟩⟩

theorem corners (d) : Inevitable (@nested d) := by
  induction d with
  | zero => exact fun _ => ⟨0,1,by decide,fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro x
    obtain ⟨f,h,g⟩ := goodPart axes (fun i => x i 0)
    obtain ⟨i,j,l,e⟩ := ih (fun k a => x (f k) a.succ)
    refine ⟨f i,f j,h l,?_⟩
    intro a
    induction a using Fin.cases with
    | zero => exact g l
    | succ a => exact e a

def restrict (x y : Nat) := if x = 0 then y else min x y

theorem clip {x y z} (h : 0 < y) :
    (restrict x y = 0 ∨ z < restrict x y) ↔ (x = 0 ∨ z < x) ∧ z < y := by
  unfold restrict
  split <;> omega

def cut {d} (a v : Vec d) (i : Fin d) : Vec d :=
  fun j => if j = i then restrict (a i) (v i) else a j

def pieces {d} (a v : Vec d) :=
  ((List.finRange d).filter fun i => 0 < v i).map (cut a v)

theorem splitBox {d} (x a v : Vec d) :
    (∃ b ∈ pieces a v, inside x b) ↔ inside x a ∧ ¬Fits v x := by
  constructor
  · rintro ⟨_,p,r⟩
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp p
    have pos : 0 < v i := of_decide_eq_true (List.mem_filter.mp m).2
    have t := r i
    simp only [cut,ite_true,clip pos] at t
    refine ⟨fun j => ?_,fun h => Nat.not_le_of_lt t.2 (h i)⟩
    by_cases l : j = i
    · subst j; exact t.1
    simpa only [cut,ite_eq_right l] using r j
  rintro ⟨u,p⟩
  obtain ⟨i,e⟩ := Classical.not_forall.mp p
  have pos : 0 < v i := by omega
  refine ⟨_,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,
    decide_eq_true pos⟩,rfl⟩,?_⟩
  intro j
  by_cases l : j = i
  · subst j
    simpa only [cut,ite_true,clip pos] using And.intro (u i) (Nat.lt_of_not_ge e)
  simpa only [cut,ite_eq_right l] using u j

def holes {d} : Basis d → List (Vec d)
  | [] => [fun _ => 0]
  | v :: u => (holes u).flatMap (fun a => pieces a v)

theorem outside {d} (u : Basis d) (x : Vec d) :
    (∃ b ∈ holes u, inside x b) ↔ ∀ v ∈ u, ¬ Fits v x := by
  induction u with
  | nil => exact ⟨fun _ _ p => (by cases p),fun _ => ⟨_,List.mem_cons_self,fun _ => .inl rfl⟩⟩
  | cons v u ih =>
    rw [holes]
    constructor
    · rintro ⟨b,p,r⟩
      obtain ⟨a,m,c⟩ := List.mem_flatMap.mp p
      obtain ⟨g,e⟩ := (splitBox x a v).mp ⟨b,c,r⟩
      exact List.forall_mem_cons.mpr ⟨e,ih.mp ⟨a,m,g⟩⟩
    intro p
    obtain ⟨e,t⟩ := List.forall_mem_cons.mp p
    obtain ⟨a,m,c⟩ := ih.mpr t
    obtain ⟨b,s,g⟩ := (splitBox x a v).mpr ⟨c,e⟩
    exact ⟨b,List.mem_flatMap.mpr ⟨_,m,s⟩,g⟩

theorem expand {d} {u v : List (Vec d)} (e : Embeds nested u v) :
    ∀ a ∈ u, ∃ b ∈ v, nested a b := by
  induction e with
  | nil => intro _ r; cases r
  | drop _ ih =>
    intro a p
    obtain ⟨b,m,r⟩ := ih _ p
    exact ⟨_,List.mem_cons_of_mem _ m,r⟩
  | keep h _ ih =>
    intro a p
    rcases List.mem_cons.mp p with rfl|p
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨b,m,r⟩ := ih _ p
    exact ⟨_,List.mem_cons_of_mem _ m,r⟩

theorem cover {d} {u v : Basis d} (e : Embeds nested (holes u) (holes v)) :
    Contains u v := by
  intro y m
  apply Classical.byContradiction
  intro p
  obtain ⟨a,t,g⟩ := (outside u y).mpr (fun x h r => p ⟨x,h,r⟩)
  obtain ⟨b,r,l⟩ := expand e _ t
  have k : inside y b := by
    intro i
    have hi := l i
    have gi := g i
    unfold below at hi
    omega
  exact (outside v y).mp ⟨b,r,k⟩ y m (fun _ => Nat.le_refl _)

theorem maclagan (d) : Inevitable (@Contains d) := by
  intro x
  obtain ⟨i,j,h,e⟩ := Embeds.higman (corners d) (fun i => holes (x i))
  exact ⟨i,j,h,cover e⟩

theorem exactRun (d n) :
    Peak (fun k => ∃ x, Avoid (@Contains d) (fun i => Small (n+i)) k x) (run d n) := by
  apply recordExact (maclagan d)
  intro i
  obtain ⟨xs,h⟩ := boxes d (n+i)
  exact ⟨words xs (n+i),fun _ s => wordsMem s.2.1 (fun a p => h _ (s.2.2 a p))⟩

end Stair

end
end TreeColors

/- ColorMaclagan.lean -/
namespace TreeColors
noncomputable section
namespace Stair
open Vectors

def tags {d} (x : Vec d) : Basis 3 :=
  (List.finRange d).map (fun i => consV i.val (consV (d-i.val) (consV (x i) default)))

theorem tagSmall {d t} (p : 0 < d) (l : d ≤ t) {x : Vec d} (b : Box t x) :
    Small t (tags x) := by
  have e : (tags x).length = d := by simp [tags]
  refine ⟨fun u => by rw [u] at e; simp at e; omega, e.symm ▸ l,?_⟩
  intro y q
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp q
  intro a
  induction a using Fin.cases with
  | zero => exact (show i.val ≤ t by omega)
  | succ a =>
    induction a using Fin.cases with
    | zero => exact (show d-i.val ≤ t by omega)
    | succ a =>
      induction a using Fin.cases with
      | zero => exact b i
      | succ a => exact Fin.elim0 a

theorem tagFit {d} {x y : Vec d} (b : Contains (tags x) (tags y)) : Fits x y := by
  intro i
  obtain ⟨u,m,r⟩ := b _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  have a : j.val ≤ i.val := r 0
  have c : d-j.val ≤ d-i.val := r (Fin.succ 0)
  have eq : j = i := Fin.ext (by omega)
  subst j
  exact r (Fin.succ (Fin.succ 0))

theorem three {n : Nat} (h : 4 ≤ n) : PlotScale.unit n < run 3 n := by
  apply Nat.lt_of_lt_of_le (Vectors.above n h)
  obtain ⟨x,b,r⟩ := (Vectors.exactRun n n).1
  apply (exactRun 3 n).2
  exact ⟨fun i => tags (x i),fun i t => tagSmall (by omega) (by omega) (b i t),
    fun i j l t e => r i j l t (tagFit e)⟩

def mark {d} (i : Nat) (u : Basis d) : Basis (d+1) :=
  u.map (consV i)

def meet {d} (x y : Basis d) := y ≠ [] ∧ Contains x y

theorem marker (d) :
    Coding (@meet d) (@Small d) (@meet (d+1)) (@Small (d+1)) mark 0 := by
  constructor
  · intro t j x _ _ l b
    refine ⟨by simpa [mark] using b.1,by simpa [mark] using b.2.1,?_⟩
    intro y e
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp e
    intro a
    induction a using Fin.cases with
    | zero => exact l
    | succ i => exact b.2.2 v m i
  intro i j x y _ _ r
  have ye : y ≠ [] := fun h => r.1 (by rw [h]; rfl)
  have map (v) (m : v ∈ y) : i ≤ j ∧ ∃ u ∈ x, Fits u v := by
    obtain ⟨w,e,h⟩ := r.2 _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    obtain ⟨u,q,rfl⟩ := List.mem_map.mp e
    exact ⟨h 0,u,q,fun a => h a.succ⟩
  obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ ye
  exact ⟨(map z m).1,ye,fun v m => (map _ m).2⟩

theorem amplify (d n : Nat) :
    bank (run d) n n - n ≤ run (d+1) n := by
  have plays (m) : ∃ x, Avoid (@meet d) (fun i => Small (m+i)) (run d m) x := by
    obtain ⟨x,b,q⟩ := (exactRun d m).1
    exact ⟨x,b,fun i j l t p => q i j l t p.2⟩
  obtain ⟨x,⟨b,q⟩,_⟩ := pack (marker d) plays n n (Nat.zero_le _) (Nat.le_refl _)
  exact (exactRun _ _).2 _ ⟨x,b,fun i j l t p => q i j l t ⟨(b j t).1,p⟩⟩

end Stair

end
end TreeColors

/- ColorStairScale.lean -/
namespace TreeColors
noncomputable section
namespace Stair
open PlotScale

/-- Auxiliary lower bounds only. The record uses neither the hierarchy
nor the coding of vectors as lists. -/
def layer : Nat → Rate
  | 0 => unit
  | r+1 => fun n => repeatOp (layer r) n n

def height (n : Nat) := layer (n-4) n

theorem iterUp {f : Rate} (s : ∀ x, 4 ≤ x → x < f x) {x} (h : 4 ≤ x)
    (i : Nat) : x+i ≤ repeatOp f i x := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (s _ (by omega))

theorem grows (r n) (h : 4 ≤ n) : n < layer r n := by
  induction r generalizing n with
  | zero => exact rise h
  | succ r ih =>
    rw [layer]
    dsimp only
    have a := iterUp ih h n
    omega

theorem mono (r) : Calculus.Bounds (layer r) (layer r) := by
  induction r with
  | zero => exact fun _ _ h l => monotone h l
  | succ r ih =>
    intro x y h l
    exact Calculus.repeatBound ih (fun _ a => Nat.le_of_lt (grows r _ a)) h l l

theorem higher {r k n} (h : 4 ≤ n) (l : r ≤ k) :
    layer r n ≤ layer k n := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [layer]
    exact Nat.le_trans ih (Calculus.repeatBound (mono j)
      (fun _ a => Nat.le_of_lt (grows j _ a)) h (Nat.le_refl _) (by omega : 1 ≤ n))

theorem next {f : Rate} {r} (s : ∀ n, 4 ≤ n → layer r n < f n)
    {n} (h : 4 ≤ n) : layer (r+1) n < bank f n n - n := by
  have b (j : Nat) : repeatOp (layer r) j n ≤ bank f j n := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rw [nextBank,repeatOp]
      have w : 4 ≤ repeatOp (layer r) j n := Nat.le_trans (by omega) (iterUp (grows r) h j)
      exact Nat.le_trans (mono r _ _ w ih) (Nat.le_trans (Nat.le_of_lt
        (s _ (Nat.le_trans w ih))) (Nat.le_add_left ..))
  have e : 0 < n := by omega
  rw [layer]
  suffices ∀ i, 0 < i → repeatOp (layer r) i n < bank f i n - n from this n e
  rintro (_|i) a
  · omega
  rw [nextBank,repeatOp]
  have w : 4 ≤ repeatOp (layer r) i n := Nat.le_trans (by omega) (iterUp (grows r) h i)
  have v := Nat.lt_of_le_of_lt (mono r _ _ w (b i))
    (s _ (Nat.le_trans h (bankBase f i n)))
  have u := bankBase f i n
  omega

theorem dominate (r n) (h : 4 ≤ n) : layer r n < run (3+r) n := by
  induction r generalizing n with
  | zero => exact three h
  | succ r ih =>
    exact Nat.lt_of_lt_of_le (next ih h) (amplify _ _)

theorem lower {n} (h : 5 ≤ n) : repeatOp unit (height n) n < run n n := by
  let r := n-4
  have a : 4 ≤ n := by omega
  have b : n ≤ layer r n := Nat.le_of_lt (grows r n a)
  have c : repeatOp unit (height n) n ≤ layer 1 (layer r n) := iterMono a b _
  have d := higher (r:=1) (k:=r) (Nat.le_trans a b) (by unfold r; omega)
  have e : layer r (layer r n) ≤ layer (r+1) n :=
    Calculus.repeatBound (mono r) (fun _ u => Nat.le_of_lt (grows r _ u))
      a (Nat.le_refl n) (by omega : 2 ≤ n)
  have f := dominate (r+1) n a
  rw [show 3+(r+1) = n by unfold r; omega] at f
  exact Nat.lt_of_le_of_lt (Nat.le_trans c (Nat.le_trans d e)) f

end Stair

theorem twentyFirstLarge : 256 ≤ twentyFirstEntry :=
  Nat.le_trans twentiethLarge (Nat.le_of_lt twentyFirstWins)

namespace PlotScale
theorem twentySecondJump : repeatOp unit (Stair.height twentyFirstEntry) twentyFirstEntry < twentySecondEntry :=
  Stair.lower (Nat.le_trans (by decide : 5 ≤ 256) twentyFirstLarge)
end PlotScale

theorem twentySecondWins : twentyFirstEntry < twentySecondEntry := by
  have h : 4 ≤ twentyFirstEntry := Nat.le_trans (by decide) twentyFirstLarge
  have w := Stair.grows (twentyFirstEntry-4) _ h
  exact Nat.lt_trans (PlotScale.steps h (Nat.lt_trans (by omega : 0 < twentyFirstEntry) w))
    PlotScale.twentySecondJump


end
end TreeColors

/- ColorMatch.lean -/
/-! The Post correspondence problem. The five distinguished letters in
the alphabet have no special status in the contest rules. -/
namespace TreeColors
noncomputable section
namespace MatchBox

inductive Sign where
  | ink (a : Option Nat)
  | bar
  | tick
  | start
  | stop
  deriving DecidableEq

open Sign
abbrev Strip := List Sign
abbrev Pair := Strip × Strip

def alphabet (n : Nat) : Strip :=
  [bar,tick,start,stop,ink none] ++ (List.range (n+1)).map (fun a => ink (some a))

def Small (n : Nat) (w : Strip) :=
  w ≠ [] ∧ w.length ≤ (n+6)^2 ∧ ∀ a ∈ w, a ∈ alphabet n
def Budget (n : Nat) (D : List Pair) :=
  D.length ≤ (n+6)^2 ∧ ∀ q ∈ D, Small n q.1 ∧ Small n q.2

def top (x : List Pair) := x.flatMap Prod.fst
def bot (x : List Pair) := x.flatMap Prod.snd
def Legal (D x : List Pair) := ∀ p ∈ x, p ∈ D
def Match (D : List Pair) (k : Nat) :=
  ∃ x, Legal D x ∧ x.length = k ∧ x ≠ [] ∧ top x = bot x
def First (n : Nat) (D : List Pair) (k : Nat) :=
  Budget n D ∧ Match D k ∧ ∀ m, Match D m → k ≤ m
def size (n : Nat) := peak (fun k => ∃ D, First n D k)

end MatchBox

def twentyThirdEntry := MatchBox.size twentySecondEntry

namespace MatchBox
open Sign

theorem attained (n : Nat) : Peak (fun k => ∃ D, First n D k) (size n) := by
  let W := words (alphabet n) ((n+6)^2)
  let L := words (Duet.pairs W) ((n+6)^2)
  have mem (u) (b : Small n u) : u ∈ W := wordsMem b.2.1 b.2.2
  have ok (D) (b : Budget n D) : D ∈ L :=
    wordsMem b.1 (fun p h => Duet.pair (mem _ (b.2 p h).1) (mem _ (b.2 p h).2))
  obtain ⟨v,e⟩ := Machine.boundOn L (First n)
    (fun _ _ _ a h => Nat.le_antisymm (a.2.2 _ h.2.1) (h.2.2 _ a.2.1))
  apply hasPeak (b:=v)
  · exact fun _ ⟨D,t⟩ => e _ (ok D t.1) _ t
  let D := [([bar],[bar])]
  have l : 1 ≤ (n+6)^2 := Nat.pow_pos (by omega)
  have t : Small n [bar] := ⟨by decide,l,by simp [alphabet]⟩
  refine ⟨1,D,⟨l,?_⟩,⟨D,fun _ x => x,rfl,by simp [D],rfl⟩,?_⟩
  · intro q m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨t,t⟩
  rintro _ ⟨x,_,rfl,p,_⟩
  exact List.length_pos_iff.mpr p

abbrev Text := List (Option Nat)

def left (x : Text) : Strip := x.flatMap (fun a => [tick,ink a])
def right (x : Text) : Strip := x.flatMap (fun a => [ink a,tick])

def tag (x : Duet.Word) : Text := x.map some
def state (s : Duet.Board) := tag s.1.reverse ++ none :: tag s.2
def startAt (s : Duet.Board) : Pair :=
  (start :: tick :: (right (state s) ++ [bar,tick]),[start])
def ending : Pair := ([stop],[tick,ink none,tick,bar,tick,stop])
def border : Pair := ([bar,tick],[tick,bar])
def tile (u v : Text) : Pair := (right v,left u)
def copy (a : Nat) := tile [some a] [some a]
def read (p : Duet.Tile) := state (p.1.1,p.2.1)
def write (p : Duet.Tile) := state (p.1.2,p.2.2)
def turn (p : Duet.Tile) := tile (read p) (write p)

def code (n : Nat) (G : Duet.Game) : List Pair :=
  [startAt G.1,ending,border] ++ ((List.range (n+1)).map copy ++ G.2.map turn)

end MatchBox

end
end TreeColors

/- ColorMatchBudget.lean -/
namespace TreeColors
noncomputable section
namespace MatchBox
open Sign

def Good (n : Nat) (x : Text) := ∀ a ∈ x, ink a ∈ alphabet n

theorem data (n a : Nat) : ink (some a) ∈ alphabet n ↔ a ≤ n := by
  simp [alphabet,Nat.lt_succ_iff]

theorem tagGood {n w} (s : ∀ a ∈ w, a ≤ n) : Good n (tag w) := by
  intro a h
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
  exact (data n v).mpr (s _ m)

theorem shape {n x y} (a : Duet.small n x) (b : Duet.small n y) :
    Good n (state (x,y)) ∧ state (x,y) ≠ [] ∧ (state (x,y)).length ≤ 2*n+3 := by
  have u := a.1
  have v := b.1
  refine ⟨?_,by simp [state],by simp [state,tag]; omega⟩
  intro i m
  rcases List.mem_append.mp m with l|r
  · exact tagGood (n:=n) (w:=x.reverse) (fun _ t => a.2 _ (List.mem_reverse.mp t)) i l
  rcases List.mem_cons.mp r with rfl|r
  · simp [alphabet]
  exact tagGood b.2 _ r

theorem lengths (x : Text) :
    (right x).length = 2*x.length ∧ (left x).length = 2*x.length := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a t ih =>
    change (ink a::tick::right t).length = _ ∧ (tick::ink a::left t).length = _
    simp only [List.length_cons,ih]; omega

theorem valid {n x} (h : Good n x) :
    (∀ a ∈ right x, a ∈ alphabet n) ∧ (∀ a ∈ left x, a ∈ alphabet n) := by
  have t : tick ∈ alphabet n := by simp [alphabet]
  constructor <;> intro a p <;> obtain ⟨i,m,l⟩ := List.mem_flatMap.mp p
  · simp at l
    rcases l with rfl|rfl
    · exact h i m
    exact t
  simp at l
  rcases l with rfl|rfl
  · exact t
  exact h i m

theorem space (n) : 4*n+10 ≤ (n+6)^2 := by
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  omega

theorem smallState {n x y} (a : Duet.small n x) (b : Duet.small n y) :
    Small n (right (state (x,y))) ∧ Small n (left (state (x,y))) := by
  obtain ⟨u,v,w⟩ := shape a b
  have l := List.length_pos_iff.mpr v
  obtain ⟨h,k⟩ := lengths (state (x,y))
  have e := space n
  exact ⟨⟨List.length_pos_iff.mp (by omega),by omega,(valid u).1⟩,
    ⟨List.length_pos_iff.mp (by omega),by omega,(valid u).2⟩⟩

theorem budget {n G} (b : Duet.Small n G) : Budget n (code n G) := by
  obtain ⟨a,c,d,h⟩ := b
  have e := space n
  refine ⟨by simp [code]; omega,?_⟩
  intro q m
  simp only [code,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range] at m
  rcases m with (rfl|rfl|rfl)|⟨x,l,rfl⟩|⟨p,t,rfl⟩
  · obtain ⟨u,_,w⟩ := shape a c
    change (state G.1).length ≤ 2*n+3 at w
    have i := (lengths (state G.1)).1
    have r := (valid u).1
    refine ⟨⟨by simp [startAt],by simp [startAt]; omega,?_⟩,
      ⟨by simp [startAt],by simp [startAt]; omega,by simp [startAt,alphabet]⟩⟩
    intro z m
    simp only [startAt,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|m|rfl|rfl
    · simp [alphabet]
    · simp [alphabet]
    · exact r _ m
    · simp [alphabet]
    · simp [alphabet]
  · simp [Small,ending,alphabet]; omega
  · simp [Small,border,alphabet]; omega
  · have v := (data n x).mpr (by omega)
    simp [copy,tile,Small,left,right,show tick ∈ alphabet n by simp [alphabet],v]
    omega
  obtain ⟨r,s,t,u⟩ := h p t
  exact ⟨(smallState s u).1,(smallState r t).2⟩

end MatchBox

end
end TreeColors

/- ColorPivot.lean -/
namespace TreeColors
noncomputable section
namespace MatchBox
open Sign Rewrite

/-- A single replacement in arbitrary left and right contexts. -/
inductive Replace (D : List Duet.Tile) : Text → Text → Prop
  | step {p} (m : p ∈ D) (a b : Text) :
      Replace D (a ++ read p ++ b) (a ++ write p ++ b)

theorem inContext {D i x y} (p : Path (Replace D) i x y) (a b : Text) :
    Path (Replace D) i (a ++ x ++ b) (a ++ y ++ b) := by
  induction p with
  | stay => exact .stay
  | via h _ ih =>
    refine .via ?_ ih
    cases h with
    | step m u v => simpa only [List.append_assoc] using Replace.step m (a++u) (v++b)

theorem merge {D i j w x y z} (p : Path (Replace D) i w x)
    (q : Path (Replace D) j y z) : Path (Replace D) (i+j) (w++y) (x++z) := by
  have h := inContext p [] y
  have e := inContext q x []
  simp only [List.append_nil] at e
  exact chain h e

theorem unpack {a : Text} (h : none ∉ a) : ∃ x, a = tag x := by
  induction a with
  | nil => exact ⟨[],rfl⟩
  | cons b a ih =>
    obtain ⟨x,e⟩ := ih (fun p => h (List.mem_cons_of_mem _ p))
    cases b with
    | none => exact False.elim (h List.mem_cons_self)
    | some b => exact ⟨b::x,by rw [e]; rfl⟩

theorem splitState {x y : Duet.Board} (e : state x = state y) : x = y := by
  have cut {u v w z : Duet.Word} (h : tag u ++ none::tag w = tag v ++ none::tag z) :
      u = v ∧ w = z := by
    induction u generalizing v with
    | nil =>
      cases v with
      | nil =>
        have f : tag w = tag z := (List.cons.inj h).2
        have t := congrArg (List.map (fun a : Option Nat => a.getD 0)) f
        exact ⟨rfl,by simpa [tag,Function.comp_def] using t⟩
      | cons => cases h
    | cons a u ih =>
      cases v with
      | nil => cases h
      | cons b v =>
        have m : some a :: (tag u ++ none::tag w) = some b :: (tag v ++ none::tag z) := h
        obtain ⟨p,q⟩ := List.cons.inj m
        have r := ih q
        exact ⟨by rw [r.1,Option.some.inj p],r.2⟩
  have l := cut e
  exact Prod.ext (by simpa using congrArg List.reverse l.1) l.2

theorem atPivot {p s a b} (h : state s = a ++ read p ++ b) :
    ∃ u v, a = tag (List.reverse u) ∧ b = tag v := by
  have one (x) : (state x).count none = 1 := by
    have c (w) : (tag w).count none = 0 := List.count_eq_zero.mpr (by simp [tag])
    simp [state,c]
  have k := one s
  rw [h,List.count_append,List.count_append,show (read p).count none = 1 from one _] at k
  obtain ⟨u,e⟩ := unpack (a:=a) (List.count_eq_zero.mp (by omega))
  obtain ⟨v,f⟩ := unpack (a:=b) (List.count_eq_zero.mp (by omega))
  exact ⟨u.reverse,v,by rw [List.reverse_reverse];exact e,f⟩

theorem pad (a b u v : Duet.Word) :
    state (a++u,b++v) = tag u.reverse ++ state (a,b) ++ tag v := by
  simp [state,tag]

theorem extract {D s y} (e : Replace D (state s) y) :
    ∃ t, y = state t ∧ Duet.Move D s t := by
  generalize h : state s = x at e
  cases e with
  | @step p m a b =>
    obtain ⟨u,v,rfl,rfl⟩ := atPivot h
    have r := splitState (h.trans (pad _ _ _ _).symm)
    subst s
    exact ⟨_,(pad _ _ u v).symm,p,m,⟨u,rfl,rfl⟩,⟨v,rfl,rfl⟩⟩

theorem simulate {D s t k} (p : Path (Replace D) k (state s) (state t)) :
    Path (Duet.Move D) k s t := by
  generalize hu : state s = u at p
  generalize hv : state t = v at p
  induction p generalizing s with
  | stay =>
    have h := splitState (hu.trans hv.symm)
    subst s
    exact .stay
  | via h _ ih =>
    rw [← hu] at h
    obtain ⟨r,e,w⟩ := extract h
    exact .via w (ih e.symm hv)

end MatchBox

end
end TreeColors

/- ColorAlignment.lean -/
namespace TreeColors
noncomputable section
namespace MatchBox
open Sign Rewrite

/-- Partial equality after some tiles. u remains to be read on this
line, v has already been printed for the next line. -/
def Bal (u v : Text) (xs : List Pair) :=
  tick :: (right u ++ bar :: tick :: (right v ++ top xs)) = bot xs

theorem peel {u v w y xs} (e : Bal u v (tile w y::xs)) :
    ∃ r, u = w++r ∧ Bal r (v++y) xs := by
  change tick :: (right u ++ bar :: tick :: (right v ++ (right y ++ top xs))) =
    left w ++ bot xs at e
  induction w generalizing u with
  | nil =>
    refine ⟨u,rfl,?_⟩
    simpa [Bal,right,List.flatMap_append,List.append_assoc,left] using e
  | cons a w ih =>
    cases u with
    | nil => cases e
    | cons b u =>
      change tick :: ink b :: tick :: (right u ++ bar :: tick ::
        (right v ++ (right y ++ top xs))) = tick :: ink a :: (left w ++ bot xs) at e
      obtain ⟨i,t⟩ := List.cons.inj (List.cons.inj e).2
      obtain ⟨r,d,z⟩ := ih t
      exact ⟨r,by rw [Sign.ink.inj i,d]; rfl,z⟩

theorem breakLine {u v xs} (e : Bal u v (border::xs)) :
    u = [] ∧ Bal v [] xs := by
  cases u with
  | nil =>
    have h : tick :: (right v ++ bar::tick::top xs) = bot xs :=
      (List.cons.inj (List.cons.inj e).2).2
    exact ⟨rfl,h⟩
  | cons a u => cases e

theorem lastLine {u v xs} (e : Bal u v (ending::xs)) :
    u = [none] ∧ v = [] := by
  cases u with
  | nil => cases e
  | cons a u =>
    cases a with
    | some => cases e
    | none =>
      cases u with
      | cons => cases e
      | nil =>
        cases v with
        | nil => exact ⟨rfl,rfl⟩
        | cons => cases e

theorem tailLegal {D q x} (p : Legal D (q::x)) :
    q ∈ D ∧ Legal D x := List.forall_mem_cons.mp p

theorem kind {q n G} (m : q ∈ code n G) :
    q = startAt G.1 ∨ q = ending ∨ q = border ∨
    (∃ a, q = copy a) ∨ ∃ p ∈ G.2, q = turn p := by
  simp only [code,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map] at m
  rcases m with (rfl|rfl|rfl)|⟨a,_,rfl⟩|⟨p,l,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl ⟨a,rfl⟩)))
  exact .inr (.inr (.inr (.inr ⟨p,l,rfl⟩)))

def Advances (D : List Duet.Tile) (q : Pair) :=
  ∃ w y, q = tile w y ∧ y ≠ [] ∧ ∃ k ≤ 1, Path (Replace D) k w y

theorem choices {q n G} (m : q ∈ code n G) :
    q = startAt G.1 ∨ q = ending ∨ q = border ∨ Advances G.2 q := by
  rcases kind m with z|z|z|⟨a,rfl⟩|⟨p,l,rfl⟩
  · exact .inl z
  · exact .inr (.inl z)
  · exact .inr (.inr (.inl z))
  · exact .inr (.inr (.inr ⟨_,_,rfl,by simp,0,by decide,.stay⟩))
  have e : Replace G.2 (read p) (write p) := by
    simpa using Replace.step l [] []
  exact .inr (.inr (.inr ⟨_,_,rfl,by simp [write,state],1,Nat.le_refl _,.via e .stay⟩))

theorem line {n G xs} (p : Legal (code n G) xs) {u v} (e : Bal u v xs) :
    (u = [none] ∧ v = []) ∨
    ∃ y t k, k + t.length < xs.length ∧ Path (Replace G.2) k u y ∧
      Legal (code n G) t ∧ Bal (v++y) [] t := by
  induction xs generalizing u v with
  | nil => cases e
  | cons q xs ih =>
    obtain ⟨m,b⟩ := tailLegal p
    rcases choices m with rfl|rfl|rfl|⟨w,y,rfl,a,k,l,j⟩
    · cases e
    · exact .inl (lastLine e)
    · obtain ⟨rfl,c⟩ := breakLine e
      exact .inr ⟨[],xs,0,by simp,.stay,b,by rw [List.append_nil]; exact c⟩
    obtain ⟨r,rfl,z⟩ := peel e
    rcases ih b z with ⟨_,t⟩|⟨w',t,h,hh,path,g,r⟩
    · exact False.elim (a (List.append_eq_nil_iff.mp t).2)
    refine .inr ⟨y++w',t,k+h,by simp only [List.length_cons]; omega,merge j path,g,?_⟩
    rwa [← List.append_assoc]

theorem allLines {n G xs} (p : Legal (code n G) xs) {u} (e : Bal u [] xs) :
    ∃ k ≤ xs.length, Path (Replace G.2) k u [none] := by
  generalize r : xs.length = m
  induction m using Nat.strongRecOn generalizing xs u with
  | ind m ih =>
    rcases line p e with ⟨rfl,_⟩|⟨y,t,k,l,a,b,c⟩
    · exact ⟨0,Nat.zero_le _,.stay⟩
    obtain ⟨j,h,d⟩ := ih t.length (by omega) b c rfl
    exact ⟨k+j,by omega,chain a d⟩

theorem rightHead {s v} (h : v ≠ []) (t b : Strip) :
    right v ++ t ≠ left s ++ b ∨ s = [] := by
  cases v with
  | nil => exact False.elim (h rfl)
  | cons a v =>
    cases s with
    | nil => exact .inr rfl
    | cons => exact .inl (fun p => by cases p)

theorem sound {n G k} (p : Match (code n G) k) :
    ∃ i < k, Duet.Clears G i := by
  obtain ⟨xs,l,rfl,h,e⟩ := p
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons q xs =>
    obtain ⟨m,b⟩ := tailLegal l
    rcases kind m with rfl|rfl|rfl|⟨a,rfl⟩|⟨p,_,rfl⟩
    · change start :: tick :: ((right (state G.1) ++ [bar,tick]) ++ top xs) =
        start :: bot xs at e
      have a : Bal (state G.1) [] xs := by
        simpa [Bal,right,List.append_assoc] using (List.cons.inj e).2
      obtain ⟨k,c,z⟩ := allLines b a
      exact ⟨k,Nat.lt_succ_of_le c,simulate (s:=G.1) (t:=([],[])) z⟩
    · cases e
    · cases e
    · cases e
    have ne : write p ≠ [] := by simp [write,state]
    have ni : read p ≠ [] := by simp [read,state]
    exact False.elim ((rightHead (s:=read p) ne (top xs) (bot xs)).elim (fun f => f e) ni)

end MatchBox

end
end TreeColors

/- ColorAssemble.lean -/
namespace TreeColors
noncomputable section
namespace MatchBox
open Sign Rewrite

theorem shift (w : Text) (g : Strip) :
    tick :: (right w ++ g) = left w ++ tick :: g := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    exact congrArg (fun l => tick::ink a::l) ih

theorem addTile {u v w y xs} (e : Bal u (v++y) xs) :
    Bal (w++u) v (tile w y::xs) := by
  change tick :: (right (w++u) ++ bar :: tick :: (right v ++ (right y ++ top xs))) =
    left w ++ bot xs
  rw [show right (w++u) = right w ++ right u from List.flatMap_append,
    List.append_assoc,shift]
  exact congrArg (List.append (left w)) (by
    simpa [Bal,right,List.flatMap_append,List.append_assoc] using e)

def Can (n : Nat) (G : Duet.Game) (u v : Text) :=
  ∃ xs, Legal (code n G) xs ∧ Bal u v xs

theorem addCopy {n G u v} {a : Duet.Word} (h : ∀ i ∈ a, i ≤ n)
    (p : Can n G u (v ++ tag a)) : Can n G (tag a ++ u) v := by
  induction a generalizing v with
  | nil => simpa [tag] using p
  | cons i a ih =>
    have l : i < n+1 := Nat.lt_succ_of_le (h _ List.mem_cons_self)
    have m : copy i ∈ code n G := List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i,List.mem_range.mpr l,rfl⟩))
    have eq : v++tag (i::a) = (v++[some i])++tag a := by simp [tag]
    rw [eq] at p
    obtain ⟨xs,b,e⟩ := ih (fun _ s => h _ (List.mem_cons_of_mem _ s)) p
    exact ⟨copy i::xs,List.forall_mem_cons.mpr ⟨m,b⟩,addTile (w:=[some i]) e⟩

def allowed (n : Nat) (s : Duet.Board) :=
  (∀ a ∈ s.1, a ≤ n) ∧ ∀ a ∈ s.2, a ≤ n

theorem move {n G s t} (b : Duet.Small n G) (h : allowed n s)
    (p : Duet.Move G.2 s t) :
    allowed n t ∧ (Can n G (state t) [] → Can n G (state s) []) := by
  obtain ⟨d,m,⟨a,r,e⟩,⟨z,f,g⟩⟩ := p
  have la : ∀ i ∈ a, i ≤ n := fun i l => h.1 _ (r.symm ▸ List.mem_append_right _ l)
  have lz : ∀ i ∈ z, i ≤ n := fun i l => h.2 _ (f.symm ▸ List.mem_append_right _ l)
  obtain ⟨_,c,_,k⟩ := b.2.2.2 _ m
  constructor
  · unfold allowed
    rw [e,g]
    exact ⟨fun i t => (List.mem_append.mp t).elim (c.2 i) (la i),
      fun i t => (List.mem_append.mp t).elim (k.2 i) (lz i)⟩
  have ts : t = (d.1.2++a,d.2.2++z) := Prod.ext e g
  have ss : s = (d.1.1++a,d.2.1++z) := Prod.ext r f
  rw [ts,ss,pad,pad]
  rintro ⟨xs,l,q⟩
  have v : Can n G [] (tag a.reverse ++ write d ++ tag z) :=
    ⟨border::xs,List.forall_mem_cons.mpr ⟨by simp [code],l⟩,
      by simpa [Bal,top,bot,right,border,write,List.append_assoc] using q⟩
  obtain ⟨ys,w,j⟩ := addCopy lz v
  rw [List.append_nil] at j
  have tileMem : turn d ∈ code n G :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  rw [List.append_assoc]
  apply addCopy (a:=a.reverse) (fun _ t => la _ (List.mem_reverse.mp t))
  exact ⟨turn d::ys,List.forall_mem_cons.mpr ⟨tileMem,w⟩,addTile (w:=read d) j⟩

theorem assemble {n G k s} (b : Duet.Small n G) (h : allowed n s)
    (p : Path (Duet.Move G.2) k s ([],[])) : Can n G (state s) [] := by
  generalize e : (([],[]) : Duet.Board) = t at p
  induction p with
  | stay =>
    rw [← e]
    exact ⟨[ending],fun _ t => by simp [code,List.mem_singleton.mp t],rfl⟩
  | via m _ ih =>
    obtain ⟨a,v⟩ := move b h m
    exact v (ih a e)

theorem complete {n G k} (b : Duet.Small n G) (p : Duet.Clears G k) :
    ∃ m, Match (code n G) m := by
  obtain ⟨xs,q,e⟩ := assemble b ⟨b.1.2,b.2.1.2⟩ p
  refine ⟨_,startAt G.1 :: xs,List.forall_mem_cons.mpr ⟨by simp [code],q⟩,rfl,
    List.cons_ne_nil _ _,?_⟩
  change start :: tick :: ((right (state G.1) ++ [bar,tick]) ++ top xs) =
    start :: bot xs
  simpa [Bal,right,List.append_assoc] using congrArg (List.cons start) e

theorem reduction {n} : Duet.longest n < size n := by
  obtain ⟨G,b,p,h⟩ := (Duet.attained n).1
  obtain ⟨q,t⟩ := minimumSpec (complete b p)
  have l := (attained n).2 _ ⟨code n G,budget b,q,t⟩
  obtain ⟨i,a,c⟩ := sound q
  exact Nat.lt_of_le_of_lt (h i c) (Nat.lt_of_lt_of_le a l)

end MatchBox

theorem twentySecondLarge : 256 ≤ twentySecondEntry :=
  Nat.le_trans twentyFirstLarge (Nat.le_of_lt twentySecondWins)

namespace PlotScale
theorem twentyThirdJump : unit twentySecondEntry < twentyThirdEntry :=
  Nat.lt_trans (Duet.Engine.lower (Nat.le_trans (by decide : 4 ≤ 256) twentySecondLarge))
    MatchBox.reduction
end PlotScale

theorem twentyThirdWins : twentySecondEntry < twentyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentySecondLarge)) PlotScale.twentyThirdJump


end
end TreeColors

/- ColorMortality.lean -/
/-! The mortality threshold for bounded palettes of 3 by 3 integer
matrices. We represent their product by its action on integer columns. -/
namespace TreeColors
noncomputable section
namespace Vanish

abbrev Column := Int × Int × Int
abbrev Matrix := Column × Column × Column

def dot (u v : Column) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def act (m : Matrix) (v : Column) := (dot m.1 v, dot m.2.1 v, dot m.2.2 v)
def applyAll (ms : List Matrix) (v : Column) := ms.foldr act v

def triples {A : Type} (l : List A) :=
  l.flatMap (fun a => (Duet.pairs l).map (Prod.mk a))

def integers (b : Nat) :=
  (List.range (b+1)).flatMap (fun i : Nat => [(i : Int),-(i : Int)])
def cap (n : Nat) := (n+7)^((n+6)^2)
def menu (n : Nat) := triples (triples (integers (cap n)))
def Budget (n : Nat) (S : List Matrix) :=
  S.length ≤ 2*(n+6)^2 ∧ ∀ m ∈ S, m ∈ menu n

def Mortal (S : List Matrix) (k : Nat) :=
  ∃ ms : List Matrix, ms.length = k ∧ (∀ m ∈ ms, m ∈ S) ∧
    ∀ v, applyAll ms v = (0,0,0)
def First (n : Nat) (S : List Matrix) (k : Nat) :=
  Budget n S ∧ Mortal S k ∧ ∀ m, Mortal S m → k ≤ m
def size (n : Nat) := peak (fun k => ∃ S, First n S k)

end Vanish

def twentyFourthEntry := Vanish.size twentyThirdEntry

namespace Vanish

theorem triple {A} {a b c : A} {l} (x : a ∈ l) (y : b ∈ l) (z : c ∈ l) :
    (a,b,c) ∈ triples l :=
  List.mem_flatMap.mpr ⟨_,x,List.mem_map.mpr ⟨_,Duet.pair y z,rfl⟩⟩

theorem signs {i b : Nat} (e : i ≤ b) :
    (i : Int) ∈ integers b ∧ -(i : Int) ∈ integers b := by
  have t := List.mem_range.mpr (Nat.lt_succ_of_le e)
  exact ⟨List.mem_flatMap.mpr ⟨_,t,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨_,t,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

theorem nonempty {S k} (p : Mortal S k) : 0 < k := by
  obtain ⟨ms,rfl,_,z⟩ := p
  cases ms with
  | nil => have h := z (1,0,0); cases h
  | cons => exact Nat.succ_pos _

theorem attained (n : Nat) : Peak (fun k => ∃ S, First n S k) (size n) := by
  let l := words (menu n) (2*(n+6)^2)
  obtain ⟨v,e⟩ := Machine.boundOn l (First n)
    (fun _ _ _ a h => Nat.le_antisymm (a.2.2 _ h.2.1) (h.2.2 _ a.2.1))
  apply hasPeak (b:=v)
  · exact fun _ ⟨S,t⟩ => e _ (wordsMem t.1.1 t.1.2) _ t
  let c : Column := (0,0,0)
  let z : Matrix := (c,c,c)
  have w := (signs (Nat.zero_le (cap n))).1
  have h := triple w w w
  refine ⟨1,[z],⟨Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (by omega : 0 < n+6)),?_⟩,
    ⟨[z],rfl,fun _ p => p,?_⟩,fun _ p => nonempty p⟩
  · intro m p
    rw [List.mem_singleton.mp p]
    exact triple h h h
  intro v
  change act z v = _
  simp [act,dot,z,c]

end Vanish

end
end TreeColors

/- ColorDigits.lean -/
namespace TreeColors
noncomputable section
namespace Vanish
open MatchBox

def digit : Sign → Nat
  | .bar => 1
  | .tick => 2
  | .start => 3
  | .stop => 4
  | .ink none => 5
  | .ink (some i) => i+6

def width (n : Nat) (u : Strip) := (n+7)^u.length
def number (n : Nat) : Strip → Nat
  | [] => 0
  | a::u => digit a + (n+7)*number n u

def Good (n : Nat) (u : Strip) := ∀ a ∈ u, a ∈ alphabet n

theorem inject {a b} (e : digit a = digit b) : a = b := by
  cases a <;> cases b
  all_goals try (rename_i u v; cases u; all_goals cases v)
  all_goals try (rename_i w; cases w)
  all_goals simp [digit] at e ⊢ <;> omega

theorem range {n a} (h : a ∈ alphabet n) : 0 < digit a ∧ digit a < n+7 := by
  simp only [alphabet,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    List.mem_range] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl)|⟨i,l,rfl⟩ <;> simp [digit] <;> omega

theorem join (n : Nat) (u v : Strip) :
    number n (u++v) = number n u + width n u * number n v := by
  induction u with
  | nil => simp [number,width]
  | cons a u ih =>
    simp only [List.cons_append,number,ih,width,List.length_cons,Nat.pow_succ',
      Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem bound {n u} (h : Good n u) : number n u < width n u := by
  induction u with
  | nil => exact Nat.zero_lt_one
  | cons a u ih =>
    have m := range (h a List.mem_cons_self)
    have v := Nat.mul_le_mul_left (n+7) (ih (fun _ t => h _ (List.mem_cons_of_mem _ t)))
    change (n+7)*(number n u+1) ≤ (n+7)*width n u at v
    rw [Nat.mul_add, Nat.mul_one] at v
    change _ < (n+7)^(u.length+1)
    rw [number,Nat.pow_succ']
    unfold width at v
    omega

theorem unique {n u v} (a : Good n u) (b : Good n v)
    (e : number n u = number n v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons d v =>
      have h := range (b _ List.mem_cons_self)
      rw [number,number] at e
      omega
  | cons c u ih =>
    have h := range (a _ List.mem_cons_self)
    cases v with
    | nil => rw [number,number] at e; omega
    | cons d v =>
      have l := range (b _ List.mem_cons_self)
      rw [number,number] at e
      have m := congrArg (fun t => t % (n+7)) e
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.2,Nat.mod_eq_of_lt l.2] at m
      have q := inject m
      subst d
      have z := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n+7) (Nat.add_left_cancel e)
      have g := ih (fun _ t => a _ (List.mem_cons_of_mem _ t))
        (fun _ t => b _ (List.mem_cons_of_mem _ t)) z
      rw [g]

end Vanish

end
end TreeColors

/- ColorMatrix.lean -/
namespace TreeColors
noncomputable section
namespace Vanish
open MatchBox

def normal (n : Nat) (p : Pair) : Matrix :=
  ((width n p.1,0,number n p.1),(0,width n p.2,number n p.2),(0,0,1))
def gate (n : Nat) (p : Pair) : Matrix :=
  let a : Int := number n p.1
  let b : Int := number n p.2
  ((a,-a,0),(b,-b,0),(1,-1,0))
def palette (n : Nat) (D : List Pair) := D.map (normal n) ++ D.map (gate n)

theorem small {n u} (h : MatchBox.Small n u) :
    ((width n u : Int) ∈ integers (cap n)) ∧
    (number n u : Int) ∈ integers (cap n) ∧
    -(number n u : Int) ∈ integers (cap n) := by
  have e : width n u ≤ cap n := Nat.pow_le_pow_right (by omega : 0 < n+7) h.2.1
  exact ⟨(signs e).1,signs (Nat.le_trans (Nat.le_of_lt (bound h.2.2)) e)⟩

theorem budget {n D} (h : MatchBox.Budget n D) : Budget n (palette n D) := by
  have zero : (0 : Int) ∈ integers (cap n) := (signs (Nat.zero_le _)).1
  have one := signs (show 1 ≤ cap n from Nat.pow_pos (by omega : 0 < n+7))
  have s := h.1
  refine ⟨by simp [palette]; omega,?_⟩
  intro m q
  rcases List.mem_append.mp q with t|t <;> obtain ⟨p,l,rfl⟩ := List.mem_map.mp t
  · obtain ⟨u,a,_⟩ := small (h.2 p l).1
    obtain ⟨v,b,_⟩ := small (h.2 p l).2
    exact triple (triple u zero a) (triple zero v b) (triple zero zero one.1)
  obtain ⟨_,a,c⟩ := small (h.2 p l).1
  obtain ⟨_,b,d⟩ := small (h.2 p l).2
  exact triple (triple a c zero) (triple b d zero) (triple one.1 one.2 zero)

def coded (n : Nat) (xs : List Pair) (t : Int) : Column :=
  ((number n (top xs) : Int)*t,(number n (bot xs) : Int)*t,t)

theorem encode {n} (p : Pair) (xs : List Pair) (t : Int) :
    act (normal n p) (coded n xs t) = coded n (p::xs) t := by
  simp only [act,dot,normal,coded,top,bot,List.flatMap_cons,join,Int.natCast_add,
    Int.natCast_mul,Int.zero_mul,Int.add_zero,Int.zero_add,Int.one_mul,Int.add_mul,
    Int.mul_assoc,Int.add_comm]

theorem test (n) (p : Pair) (v : Column) :
    act (gate n p) v = coded n [p] (v.1-v.2.1) := by
  simp [act,dot,gate,coded,top,bot,Int.mul_add,Int.neg_mul,Int.mul_neg,Int.sub_eq_add_neg]

theorem readAll (n) (xs ys : List Pair) (t : Int) :
    applyAll (xs.map (normal n)) (coded n ys t) = coded n (xs++ys) t := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change act (normal n p) (applyAll (xs.map (normal n)) (coded n ys t)) = _
    rw [ih,encode]
    rfl

end Vanish

end
end TreeColors

/- ColorProduct.lean -/
namespace TreeColors
noncomputable section
namespace Vanish
open MatchBox

def From (S ms : List Matrix) := ∀ m ∈ ms, m ∈ S

theorem produce {D x} (n : Nat) (p : Legal D x) (ne : x ≠ []) :
    ∃ ms, From (palette n D) ms ∧ ms.length = x.length ∧
      ∀ v, applyAll ms v = coded n x (v.1-v.2.1) := by
  induction x with
  | nil => exact False.elim (ne rfl)
  | cons a x ih =>
    obtain ⟨m,q⟩ := tailLegal p
    by_cases e : x = []
    · subst x
      refine ⟨[gate n a],?_,rfl,test _ _⟩
      intro z l
      rw [List.mem_singleton.mp l]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    obtain ⟨ms,t,r,h⟩ := ih q e
    refine ⟨normal n a::ms,List.forall_mem_cons.mpr
      ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩),t⟩,
      by simp [r],?_⟩
    intro v
    change act (normal n a) (applyAll ms v) = _
    rw [h,encode]

theorem kill {D k} (n : Nat) (p : Match D k) : Mortal (palette n D) (k+1) := by
  obtain ⟨x,l,rfl,ne,h⟩ := p
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨ms,t,r,v⟩ := produce n l ne
  refine ⟨gate n a::ms,by simp [r],List.forall_mem_cons.mpr
    ⟨List.mem_append_right _ (List.mem_map.mpr ⟨a,l a m,rfl⟩),t⟩,?_⟩
  intro u
  change act (gate n a) (applyAll ms u) = _
  rw [v,test]
  simp [coded,h]

theorem validStrings {n D x} (h : MatchBox.Budget n D) (p : Legal D x) :
    Good n (top x) ∧ Good n (bot x) := by
  constructor <;> intro a m <;> obtain ⟨q,b,t⟩ := List.mem_flatMap.mp m
  · exact (h.2 q (p q b)).1.2.2 _ t
  exact (h.2 q (p q b)).2.2.2 _ t

/-- The image of (1,0,0) before a first test and after the last test
in a product with no shorter match. -/
def Alive (n : Nat) (D : List Pair) (b : Nat) (v : Column) :=
  (∃ r : Int, r ≠ 0 ∧ v = (r,0,0)) ∨
  ∃ x t, Legal D x ∧ x ≠ [] ∧ x.length ≤ b ∧ t ≠ 0 ∧ v = coded n x t

theorem unequal {n D b v} (h : MatchBox.Budget n D) (e : Alive n D b v)
    (q : ∀ k ≤ b, ¬ Match D k) : v.1 ≠ v.2.1 := by
  rcases e with ⟨r,m,rfl⟩|⟨x,t,l,a,c,y,rfl⟩
  · exact m
  intro z
  change (number n (top x) : Int)*t = (number n (bot x) : Int)*t at z
  have f := Int.eq_of_mul_eq_mul_right y z
  obtain ⟨u,v⟩ := validStrings h l
  exact q x.length c ⟨x,l,rfl,a,unique u v (Int.ofNat_inj.mp f)⟩

theorem extend {n D b v} {p : Pair} (m : p ∈ D) (e : Alive n D b v) :
    Alive n D (b+1) (act (normal n p) v) := by
  rcases e with ⟨r,t,rfl⟩|⟨x,t,l,a,c,y,rfl⟩
  · have w : width n p.1 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < n+7))
    exact .inl ⟨_,Int.mul_ne_zero (Int.ofNat_ne_zero.mpr w) t,by simp [act,normal,dot]⟩
  exact .inr ⟨p::x,t,List.forall_mem_cons.mpr ⟨m,l⟩,List.cons_ne_nil _ _,
    Nat.succ_le_succ c,y,encode p x t⟩

theorem survive {n D ms} (h : MatchBox.Budget n D) (p : From (palette n D) ms)
    (q : ∀ k < ms.length, ¬ Match D k) :
    Alive n D ms.length (applyAll ms (1,0,0)) := by
  induction ms with
  | nil => exact .inl ⟨1,by decide,rfl⟩
  | cons m ms ih =>
    obtain ⟨b,l⟩ := List.forall_mem_cons.mp p
    have e := ih l (fun k t => q k (Nat.lt_succ_of_lt t))
    rcases List.mem_append.mp b with f|f <;> obtain ⟨a,m,rfl⟩ := List.mem_map.mp f
    · exact extend m e
    let v := applyAll ms (1,0,0)
    have u : v.1 ≠ v.2.1 := unequal h e (fun k t => q k (Nat.lt_succ_of_le t))
    exact .inr ⟨[a],v.1-v.2.1,fun _ w => (List.mem_singleton.mp w).symm ▸ m,
      by simp,Nat.succ_pos _,by omega,test _ _ _⟩

theorem decode {n D k} (h : MatchBox.Budget n D) (p : Mortal (palette n D) k) :
    ∃ j < k, Match D j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨ms,rfl,l,z⟩ := p
  have e := survive h l (fun j a b => no ⟨j,a,b⟩)
  rw [z] at e
  rcases e with ⟨r,m,f⟩|⟨x,t,_,_,_,y,g⟩
  · exact m (Prod.mk.inj f).1.symm
  exact y (Prod.mk.inj (Prod.mk.inj g).2).2.symm

theorem exactCost {n D k} (p : MatchBox.First n D k) :
    First n (palette n D) (k+1) := by
  refine ⟨budget p.1,kill n p.2.1,?_⟩
  intro j t
  obtain ⟨i,l,q⟩ := decode p.1 t
  exact Nat.lt_of_le_of_lt (p.2.2 _ q) l

theorem reduction {n} : MatchBox.size n < size n := by
  obtain ⟨D,p⟩ := (MatchBox.attained n).1
  exact (attained n).2 _ ⟨_,exactCost p⟩

end Vanish

theorem twentyThirdLarge : 256 ≤ twentyThirdEntry :=
  Nat.le_trans twentySecondLarge (Nat.le_of_lt twentyThirdWins)

namespace PlotScale
theorem twentyFourthJump : unit twentyThirdEntry < twentyFourthEntry :=
  Nat.lt_trans (Duet.Engine.lower (Nat.le_trans (by decide : 4 ≤ 256) twentyThirdLarge))
    (Nat.lt_trans MatchBox.reduction Vanish.reduction)
end PlotScale

theorem twentyFourthWins : twentyThirdEntry < twentyFourthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentyThirdLarge)) PlotScale.twentyFourthJump


end
end TreeColors

/- ColorMix.lean -/
/-! Exact mixing in a four-state system. All probability matrices are
strictly positive and doubly stochastic. Their common denominator is
16 r. Products act on integer weights before division. -/
namespace TreeColors
noncomputable section
namespace Mix
open Vanish

abbrev Four (A : Type) := A × A × A × A
abbrev Mass := Four Int
abbrev Kernel := Four Mass

def Each {A} (P : A → Prop) (v : Four A) :=
  P v.1 ∧ P v.2.1 ∧ P v.2.2.1 ∧ P v.2.2.2
def total (v : Mass) := v.1 + v.2.1 + v.2.2.1 + v.2.2.2
def flat (v : Mass) := v.2.1 = v.1 ∧ v.2.2.1 = v.1 ∧ v.2.2.2 = v.1
def step (K : Kernel) (v : Mass) : Mass :=
  let row := fun a : Mass => a.1*v.1 + dot a.2 v.2
  (row K.1,row K.2.1,row K.2.2.1,row K.2.2.2)
def evolve (ks : List Kernel) (v : Mass) := ks.foldr step v

def radius (n : Nat) := 21 * cap n
def near (r : Nat) (x : Int) := (x-4*(r : Int)).natAbs ≤ r

def Fair (r : Nat) (K : Kernel) :=
  Each (Each (near r)) K ∧
  Each (fun row => total row = 16*(r : Int)) K ∧
  ∀ v, total (step K v) = 16*(r : Int)*total v

def Budget (n : Nat) (S : List Kernel) :=
  S.length ≤ 2*(n+6)^2 ∧ ∀ K ∈ S, Fair (radius n) K
def Mixed (S : List Kernel) (k : Nat) :=
  ∃ ks : List Kernel, ks.length = k ∧ (∀ K ∈ ks, K ∈ S) ∧ ∀ v, flat (evolve ks v)
def First (n : Nat) (S : List Kernel) (k : Nat) :=
  Budget n S ∧ Mixed S k ∧ ∀ m, Mixed S m → k ≤ m
def size (n : Nat) := peak (fun k => ∃ S, First n S k)

end Mix

def twentyFifthEntry := Mix.size twentyFourthEntry

namespace Mix
open Vanish

def four {A : Type} (l : List A) :=
  l.flatMap (fun a => (triples l).map (Prod.mk a))

theorem fourMem {A : Type} {P : A → Prop} {l : List A}
    (e : ∀ a, P a → a ∈ l) (v : Four A) (p : Each P v) : v ∈ four l :=
  List.mem_flatMap.mpr ⟨_,e _ p.1,List.mem_map.mpr ⟨_,
    triple (e _ p.2.1) (e _ p.2.2.1) (e _ p.2.2.2),rfl⟩⟩

theorem interval (r : Nat) (a : Int) (e : near r a) :
    a ∈ (List.range (5*r+1)).map Int.ofNat := by
  unfold near at e
  exact List.mem_map.mpr ⟨a.toNat,List.mem_range.mpr (by omega),by change (a.toNat : Int) = a;omega⟩

theorem finite (n : Nat) :
    ∃ b, ∀ S k, First n S k → k ≤ b := by
  let l := four (four ((List.range (5*radius n+1)).map Int.ofNat))
  let w := words l (2*(n+6)^2)
  obtain ⟨v,e⟩ := Machine.boundOn w (First n)
    (fun _ _ _ a h => Nat.le_antisymm (a.2.2 _ h.2.1) (h.2.2 _ a.2.1))
  refine ⟨v,fun S k p => e _ (wordsMem p.1.1 ?_) k p⟩
  exact fun K t => fourMem (fourMem (interval _)) K (p.1.2 _ t).1

theorem positive (n) : 0 < radius n :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < n+7))

theorem uniform {S k} (p : Mixed S k) : 0 < k := by
  obtain ⟨ks,rfl,_,z⟩ := p
  cases ks with
  | nil =>
    have h : (0 : Int) = 1 := (z (1,0,0,0)).1
    omega
  | cons => exact Nat.succ_pos _

end Mix

end
end TreeColors

/- ColorEstimate.lean -/
namespace TreeColors
noncomputable section
namespace Mix
open Vanish

def Within (b : Nat) (v : Mass) := Each (fun a : Int => a.natAbs ≤ b) v
def sub (v w : Mass) : Mass :=
  (v.1-w.1,v.2.1-w.2.1,v.2.2.1-w.2.2.1,v.2.2.2-w.2.2.2)

theorem diff (K : Kernel) (v w : Mass) : step K (sub v w) = sub (step K v) (step K w) := by
  simp only [sub,step,dot,Prod.mk.injEq]
  grind

theorem closeRow {a v r b} (u : Each (near r) a) (h : total v = 0) (s : Within b v) :
    (a.1*v.1 + dot a.2 v.2).natAbs ≤ 4*r*b := by
  let f := fun x y : Int => (x-4*(r : Int))*y
  have p {x y} (l : near r x) (m : Int.natAbs y ≤ b) : (f x y).natAbs ≤ r*b := by
    unfold f;rw [Int.natAbs_mul]
    exact Nat.mul_le_mul l m
  have e : a.1*v.1 + dot a.2 v.2 =
      f a.1 v.1 + f a.2.1 v.2.1 + f a.2.2.1 v.2.2.1 + f a.2.2.2 v.2.2.2 := by
    unfold total at h
    unfold f dot
    grind
  rw [e]
  have t := p u.1 s.1
  have q := p u.2.1 s.2.1
  have m := p u.2.2.1 s.2.2.1
  have d := p u.2.2.2 s.2.2.2
  have z := Int.natAbs_add_le (f a.1 v.1) (f a.2.1 v.2.1)
  have w := Int.natAbs_add_le (f a.1 v.1 + f a.2.1 v.2.1) (f a.2.2.1 v.2.2.1)
  have j := Int.natAbs_add_le (f a.1 v.1 + f a.2.1 v.2.1 + f a.2.2.1 v.2.2.1)
    (f a.2.2.2 v.2.2.2)
  rw [Nat.mul_assoc]
  omega

theorem closeStep {r K b v} (a : Fair r K) (h : total v = 0) (s : Within b v) :
    total (step K v) = 0 ∧ Within (4*r*b) (step K v) := by
  refine ⟨by rw [a.2.2,h,Int.mul_zero],?_⟩
  exact ⟨closeRow a.1.1 h s,closeRow a.1.2.1 h s,closeRow a.1.2.2.1 h s,
    closeRow a.1.2.2.2 h s⟩

/-- Divide by (16r)^k to get a factor 1/4^k, for every schedule. -/
theorem contract {r : Nat} {ks : List Kernel} {v w b}
    (a : ∀ K ∈ ks, Fair r K) (h : total v = total w) (s : Within b (sub v w)) :
    Within ((4*r)^ks.length*b) (sub (evolve ks v) (evolve ks w)) := by
  have t : total (sub v w) = 0 := by unfold total at h ⊢;simp only [sub]; omega
  suffices total (sub (evolve ks v) (evolve ks w)) = 0 ∧
      Within ((4*r)^ks.length*b) (sub (evolve ks v) (evolve ks w)) from this.2
  induction ks with
  | nil => rw [List.length_nil,Nat.pow_zero,Nat.one_mul];exact ⟨t,s⟩
  | cons K ks ih =>
    obtain ⟨q,m⟩ := List.forall_mem_cons.mp a
    obtain ⟨c,d⟩ := ih m
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    have e := closeStep q c d
    rw [diff] at e
    exact e

end Mix

end
end TreeColors

/- ColorBalance.lean -/
namespace TreeColors
noncomputable section
namespace Mix
open Vanish

def delta (w : Mass) : Column := (w.2.1-w.1,w.2.2.1-w.1,w.2.2.2-w.1)
def scale (a : Int) (v : Column) : Column := (a*v.1,a*v.2.1,a*v.2.2)

def bias (r : Nat) (x : Column) : Mass :=
  let a := 4*(r : Int)
  (a-x.1-x.2.1-x.2.2,a+x.1,a+x.2.1,a+x.2.2)
def offset (A : Matrix) (x : Column) : Column :=
  (4*x.1-A.1.1-A.2.1.1-A.2.2.1,
   4*x.2.1-A.1.2.1-A.2.1.2.1-A.2.2.2.1,
   4*x.2.2-A.1.2.2-A.2.1.2.2-A.2.2.2.2)
def encode (r : Nat) (A : Matrix) : Kernel :=
  let u := fun x => bias r (offset A x)
  (u (0,0,0),u A.1,u A.2.1,u A.2.2)

theorem flatIff (w : Mass) : flat w ↔ delta w = (0,0,0) := by
  simp only [flat,delta,Prod.mk.injEq]
  omega

theorem rowTotal (r x) : total (bias r x) = 16*(r : Int) := by
  simp only [total,bias]
  omega

theorem action (r x v) : (bias r x).1*v.1 + dot (bias r x).2 v.2 =
    4*(r : Int)*total v + dot x (delta v) := by
  simp only [dot,bias,total,delta]
  grind

theorem offs (A x w) : dot (offset A x) w =
    4 * dot x w - dot A.1 w - dot A.2.1 w - dot A.2.2 w := by
  simp only [dot,offset]
  grind

theorem zeroDot (w) : dot (0,0,0) w = 0 := by simp [dot]

theorem conserve (r A w) : total (step (encode r A) w) = 16*(r : Int)*total w := by
  simp only [total,step,encode,action,offs,zeroDot]
  grind

theorem conjugate (r A w) :
    delta (step (encode r A) w) = scale 4 (act A (delta w)) := by
  simp only [delta,step,encode,action,offs,zeroDot,scale,act,Prod.mk.injEq]
  omega

def bounded (b : Nat) (u : Column) :=
  u.1.natAbs ≤ b ∧ u.2.1.natAbs ≤ b ∧ u.2.2.natAbs ≤ b

theorem rowBound {b u} (p : u ∈ triples (integers b)) : bounded b u := by
  have m {x} (t : x ∈ integers b) : x.natAbs ≤ b := by
    obtain ⟨i,e,h⟩ := List.mem_flatMap.mp t
    have l := List.mem_range.mp e
    simp at h
    rcases h with rfl|rfl <;> omega
  obtain ⟨x,h,i⟩ := List.mem_flatMap.mp p
  obtain ⟨z,g,rfl⟩ := List.mem_map.mp i
  obtain ⟨y,t,q⟩ := List.mem_flatMap.mp g
  obtain ⟨w,f,rfl⟩ := List.mem_map.mp q
  exact ⟨m h,m t,m f⟩
theorem offsetOne {b : Nat} {a c d x : Int} (p : a.natAbs ≤ b) (q : c.natAbs ≤ b)
    (s : d.natAbs ≤ b) (t : x.natAbs ≤ b) : (4*x-a-c-d).natAbs ≤ 7*b := by omega

theorem biasFair {b u} (h : bounded (7*b) u) :
    Each (near (21*b)) (bias (21*b) u) := by
  unfold bounded at h
  simp only [Each,near,bias]
  omega


theorem rowFair {b} {A : Matrix} {x} (p : bounded b A.1) (q : bounded b A.2.1)
    (s : bounded b A.2.2) (t : bounded b x) :
    Each (near (21*b)) (bias (21*b) (offset A x)) := by
  apply biasFair
  exact ⟨offsetOne p.1 q.1 s.1 t.1,offsetOne p.2.1 q.2.1 s.2.1 t.2.1,
    offsetOne p.2.2 q.2.2 s.2.2 t.2.2⟩

theorem assemble {b x y w} (u : bounded b x) (v : bounded b y) (z : bounded b w) :
    Fair (21*b) (encode (21*b) (x,y,w)) := by
  have t : bounded b (0,0,0) := by simp [bounded]
  exact ⟨⟨rowFair (A:=(x,y,w)) u v z t,rowFair (A:=(x,y,w)) u v z u,
    rowFair (A:=(x,y,w)) u v z v,rowFair (A:=(x,y,w)) u v z z⟩,
    ⟨rowTotal _ _,rowTotal _ _,rowTotal _ _,rowTotal _ _⟩,conserve _ _⟩

theorem fairAt {b A} (h : A ∈ triples (triples (integers b))) :
    Fair (21*b) (encode (21*b) A) := by
  obtain ⟨x,hx,i⟩ := List.mem_flatMap.mp h
  obtain ⟨z,g,rfl⟩ := List.mem_map.mp i
  obtain ⟨y,t,q⟩ := List.mem_flatMap.mp g
  obtain ⟨w,f,rfl⟩ := List.mem_map.mp q
  have u := rowBound hx
  have v := rowBound t
  have z := rowBound f
  exact assemble u v z

theorem fair {n A} (h : A ∈ menu n) : Fair (radius n) (encode (radius n) A) :=
  fairAt (b:=cap n) h

theorem product (r : Nat) (ms : List Matrix) (v : Mass) :
    delta (evolve (ms.map (encode r)) v) =
      scale (4^ms.length) (applyAll ms (delta v)) := by
  induction ms with
  | nil => simp [evolve,applyAll,scale]
  | cons m ms ih =>
    change delta (step (encode r m) (evolve (ms.map (encode r)) v)) =
      scale _ (act m (applyAll ms (delta v)))
    rw [conjugate,ih,List.length_cons,Int.pow_succ]
    generalize applyAll ms (delta v) = t
    generalize (4 : Int)^ms.length = f
    simp only [scale,act,dot,Prod.mk.injEq]
    grind

theorem exactMix (r : Nat) (ms : List Matrix) :
    (∀ v, flat (evolve (ms.map (encode r)) v)) ↔
    (∀ w, applyAll ms w = (0,0,0)) := by
  simp only [flatIff,product]
  constructor
  · intro h w
    have q := h (0,w)
    rw [show delta (0,w) = w by simp [delta]] at q
    have t : (4 : Int)^ms.length ≠ 0 := Int.pow_ne_zero (by decide : (4 : Int) ≠ 0)
    simpa [scale,Int.mul_eq_zero,t,Prod.ext_iff] using q
  intro h v
  rw [h]
  simp [scale]

end Mix

end
end TreeColors

/- ColorSchedule.lean -/
namespace TreeColors
noncomputable section
namespace Mix
open Vanish

def fleet (n : Nat) (S : List Matrix) := S.map (encode (radius n))

theorem mapBudget {n S} (b : Vanish.Budget n S) : Budget n (fleet n S) := by
  refine ⟨by simpa [fleet] using b.1,?_⟩
  intro K m
  obtain ⟨A,t,rfl⟩ := List.mem_map.mp m
  exact fair (b.2 _ t)

theorem unmap {A B : Type} (f : A → B) {l : List A} {x : List B}
    (h : ∀ y ∈ x, y ∈ l.map f) :
    ∃ u : List A, (∀ a ∈ u, a ∈ l) ∧ x = u.map f := by
  induction x with
  | nil => exact ⟨[],fun _ m => (by cases m),rfl⟩
  | cons a x ih =>
    obtain ⟨m,t⟩ := List.forall_mem_cons.mp h
    obtain ⟨b,p,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,e,rfl⟩ := ih t
    exact ⟨b::u,List.forall_mem_cons.mpr ⟨p,e⟩,rfl⟩

theorem schedule {n S k} : Mixed (fleet n S) k ↔ Mortal S k := by
  constructor
  · rintro ⟨ks,d,b,h⟩
    obtain ⟨ms,m,rfl⟩ := unmap _ b
    exact ⟨ms,by simpa using d,m,(exactMix _ _).mp h⟩
  rintro ⟨ms,d,b,h⟩
  refine ⟨ms.map (encode (radius n)),by simpa using d,?_,(exactMix _ _).mpr h⟩
  intro K p
  obtain ⟨A,t,rfl⟩ := List.mem_map.mp p
  exact List.mem_map.mpr ⟨_,b A t,rfl⟩

theorem transport {n S k} (h : Vanish.First n S k) : First n (fleet n S) k :=
  ⟨mapBudget h.1,schedule.mpr h.2.1,fun _ t => h.2.2 _ (schedule.mp t)⟩

theorem attained (n : Nat) : Peak (fun k => ∃ S, First n S k) (size n) := by
  obtain ⟨b,h⟩ := finite n
  obtain ⟨S,t⟩ := (Vanish.attained n).1
  exact hasPeak (b:=b) (fun _ ⟨_,e⟩ => h _ _ e) ⟨_,_,transport t⟩

theorem lower (n) : Vanish.size n ≤ size n := by
  obtain ⟨S,t⟩ := (Vanish.attained n).1
  exact (attained n).2 _ ⟨_,transport t⟩

end Mix

theorem twentyFourthLarge : 256 ≤ twentyFourthEntry :=
  Nat.le_trans twentyThirdLarge (Nat.le_of_lt twentyFourthWins)

namespace PlotScale
theorem twentyFifthJump : unit twentyFourthEntry < twentyFifthEntry :=
  Nat.lt_of_lt_of_le (Nat.lt_trans (Duet.Engine.lower
    (Nat.le_trans (by decide : 4 ≤ 256) twentyFourthLarge))
    (Nat.lt_trans MatchBox.reduction Vanish.reduction)) (Mix.lower _)
end PlotScale

theorem twentyFifthWins : twentyFourthEntry < twentyFifthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentyFourthLarge)) PlotScale.twentyFifthJump


end
end TreeColors

/- ColorPattern.lean -/
/-! Pattern containment for separable permutations. A fork places
the left block first in position order, and either below (false) or
above (true) the right block in value order. -/
namespace TreeColors
open Classical
noncomputable section
namespace Orders

inductive Perm
  | point
  | fork (down : Bool) (u v : Perm)
  deriving Inhabited
open Perm

def width : Perm → Nat
  | point => 1
  | fork _ u v => width u + width v

/-- For i < j, does the earlier position have the higher value? -/
def inv : Perm → Nat → Nat → Bool
  | point, _, _ => false
  | fork s u v, i, j =>
    if j < width u then inv u i j
    else if i < width u then s
    else inv v (i-width u) (j-width u)

def Witness (p q : Perm) (f : Rate) :=
  (∀ i, i < width p → f i < width q) ∧
    ∀ i j, i < j → j < width p →
      f i < f j ∧ inv p i j = inv q (f i) (f j)

def Pattern (p q : Perm) := ∃ f, Witness p q f
def Small (t : Nat) (p : Perm) := width p ≤ (t+2)^2
def run (n : Nat) := record Pattern (fun i => Small (n+i))

end Orders

def twentySixthEntry := Orders.run twentyFifthEntry

namespace Orders
open Perm

theorem positive (x : Perm) : 0 < width x := by
  induction x with
  | point => exact Nat.zero_lt_one
  | fork _ a b ih jh => rw [width]; omega

theorem prior {p q f} (h : Witness p q f) (i : Nat) (e : i < width p) : i ≤ f i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt (ih (by omega)) (h.2 _ _ (Nat.lt_succ_self i) e).1

theorem short {p q} (h : Pattern p q) : width p ≤ width q := by
  obtain ⟨f,t⟩ := h
  have u := positive p
  have e : width p - 1 < width p := by omega
  have c := prior t _ e
  have d := t.1 _ e
  omega

theorem self (p) : Pattern p p := ⟨id,fun _ h => h,fun _ _ l _ => ⟨l,rfl⟩⟩

theorem left {a b} (h : Pattern a b) (s c) : Pattern a (fork s b c) := by
  obtain ⟨f,bound,e⟩ := h
  refine ⟨f,fun i l => Nat.lt_of_lt_of_le (bound i l) (Nat.le_add_right ..),?_⟩
  intro i j l t
  rw [inv,ite_eq_left (bound j t)]
  exact e _ _ l t

theorem right {a c} (h : Pattern a c) (s b) : Pattern a (fork s b c) := by
  obtain ⟨f,bound,e⟩ := h
  refine ⟨fun i => width b + f i,fun i l => Nat.add_lt_add_left (bound i l) _,?_⟩
  intro i j l t
  obtain ⟨u,v⟩ := e i j l t
  simp only [inv,ite_eq_right (by omega : ¬ width b + f j < width b),
    ite_eq_right (by omega : ¬ width b + f i < width b),Nat.add_sub_cancel_left]
  exact ⟨Nat.add_lt_add_left u _,v⟩

theorem both {a b x y} (h : Pattern a x) (g : Pattern b y) (s) :
    Pattern (fork s a b) (fork s x y) := by
  obtain ⟨f,t,u⟩ := h
  obtain ⟨k,r,e⟩ := g
  let v := fun i => if i < width a then f i else width x+k (i-width a)
  refine ⟨v,?_,?_⟩
  · intro i l
    rw [width] at l ⊢
    unfold v
    split
    · exact Nat.lt_of_lt_of_le (t i (by omega)) (Nat.le_add_right ..)
    exact Nat.add_lt_add_left (r _ (by omega)) _
  intro i j l p
  rw [width] at p
  by_cases w : j < width a
  · have z : i < width a := by omega
    simp only [v,ite_eq_left w,ite_eq_left z,inv,ite_eq_left (t j w)]
    exact u i j l w
  have mid : ¬ width x + k (j-width a) < width x := by omega
  by_cases d : i < width a
  · have m := t i d
    simp only [v,ite_eq_right w,ite_eq_left d,inv,ite_eq_right mid,ite_eq_left m]
    exact ⟨by omega,trivial⟩
  have low : ¬ width x + k (i-width a) < width x := by omega
  simp only [v,ite_eq_right w,ite_eq_right d,inv,ite_eq_right mid,ite_eq_right low,
    Nat.add_sub_cancel_left]
  obtain ⟨c,z⟩ := e (i-width a) (j-width a) (by omega) (by omega)
  exact ⟨Nat.add_lt_add_left c _,z⟩

inductive Sub : Perm → Perm → Prop
  | l (a b s) : Sub a (fork s a b)
  | r (a b s) : Sub b (fork s a b)

theorem smallChild {a b} (e : Sub a b) : width a < width b := by
  cases e with
  | l a b _ => exact Nat.lt_add_of_pos_right (positive b)
  | r a b _ => exact Nat.lt_add_of_pos_left (positive a)

theorem ordered : Inevitable Pattern := by
  apply inevitableMinimal width
  intro x b
  have s : Inevitable (fun p q : Under Sub x => Pattern p.val q.val) := by
    apply childrenGood b smallChild
    intro a c d p e
    cases e with
    | l => exact left p _ _
    | r => exact right p _ _
  have node (i) : ∃ u v : Under Sub x, ∃ t, x i = fork t u.val v.val := by
    cases e : x i with
    | point =>
      apply False.elim
      apply b.1 i (i+1) (Nat.lt_succ_self _)
      rw [e]
      exact ⟨fun _ => 0,fun _ _ => positive _,fun i j _ p => by change j < 1 at p;omega⟩
    | fork t a c => exact ⟨⟨a,i,e.symm ▸ Sub.l a c t⟩,⟨c,i,e.symm ▸ Sub.r a c t⟩,t,rfl⟩
  let u := fun i => choose (node i)
  let v := fun i => choose (choose_spec (node i))
  let t := fun i => choose (choose_spec (choose_spec (node i)))
  have e (i) : x i = fork (t i) (u i).val (v i).val :=
    choose_spec (choose_spec (choose_spec (node i)))
  obtain ⟨f,inc,fg⟩ := goodPart s u
  obtain ⟨g,jmp,gg⟩ := goodPart s (fun i => v (f i))
  obtain ⟨p,l,_,r⟩ := Ramsey.infiniteFiber (d:=2)
    (fun i => (t (f (g i))).toNat) (fun i => by cases t (f (g i)) <;> decide)
  have same : t (f (g (p 0))) = t (f (g (p 1))) := by
    have c := (r 0).trans (r 1).symm
    cases h : t (f (g (p 0))) <;> cases k : t (f (g (p 1))) <;>
      simp [h,k,Bool.toNat] at c ⊢
  have d := l (Nat.lt_succ_self 0)
  apply b.1 _ _ (inc (jmp d))
  rw [e,e (f (g (p 1))),same]
  exact both (fg (jmp d)) (gg d) _

def pool : Nat → List Perm
  | 0 => []
  | t+1 => point :: [false,true].flatMap (fun s =>
      (pool t).flatMap (fun a => (pool t).map (fork s a)))

theorem generated {x t} (e : width x ≤ t) : x ∈ pool t := by
  induction t generalizing x with
  | zero => exact False.elim (Nat.not_le_of_lt (positive _) e)
  | succ t ih =>
    rw [pool]
    cases x with
    | point => exact List.mem_cons_self
    | fork s a b =>
      have u := positive a
      have v := positive b
      rw [width] at e
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨s,by cases s <;> simp,List.mem_flatMap.mpr
        ⟨a,ih (by omega),List.mem_map.mpr ⟨b,ih (by omega),rfl⟩⟩⟩

theorem exactRun (n : Nat) :
    Peak (fun k => ∃ x, Avoid Pattern (fun i => Small (n+i)) k x) (run n) :=
  recordExact ordered (fun i => ⟨pool ((n+i+2)^2),fun _ h => generated h⟩)

end Orders

end
end TreeColors

/- ColorLayers.lean -/
namespace TreeColors
noncomputable section
namespace Orders
open Perm

def line (s : Bool) : Nat → Perm
  | 0 => point
  | n+1 => fork s point (line s n)

theorem length (s n) : width (line s n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [line,width,ih,width]; omega

theorem slope {n i j} (s) (l : i < j) (t : j < n+1) :
    inv (line s n) i j = s := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [line,inv,width,ite_eq_right (by omega : ¬j < 1)]
    split
    · rfl
    exact ih (by omega) (by omega)

theorem intoRight {p q t s f} (h : Witness p (fork s q t) f)
    (e : width q ≤ f 0) : Witness p t (fun i => f i-width q) := by
  have m (j) (l : j < width p) : width q ≤ f j := by
    cases j with
    | zero => exact e
    | succ j => exact Nat.le_trans e (Nat.le_of_lt (h.2 0 _ (Nat.succ_pos _) l).1)
  constructor
  · intro i l
    have u := h.1 i l
    rw [width] at u
    dsimp only
    have v := m _ l
    omega
  intro i j l r
  have a := m i (by omega)
  have b := m j r
  obtain ⟨c,v⟩ := h.2 i j l r
  rw [inv,ite_eq_right (Nat.not_lt.mpr b),ite_eq_right (Nat.not_lt.mpr a)] at v
  exact ⟨by dsimp only; omega,v⟩

/-- If an embedding starts in the first run of the target, the entire
first run stays there. The rest must go into the second block. -/
theorem aligned {a b u v s f}
    (h : Witness (fork s (line (!s) a) u) (fork s (line (!s) b) v) f)
    (e : f 0 < b+1) : a ≤ b ∧ Pattern u v := by
  have base : width (fork s (line (!s) a) u) = a+1+width u := by rw [width,length]
  have top : width (fork s (line (!s) b) v) = b+1+width v := by rw [width,length]
  have head (i) (l : i < a+1) : f i < b+1 := by
    by_cases w : i = 0
    · rw [w]; exact e
    apply Nat.lt_of_not_ge
    intro c
    have z := (h.2 0 i (by omega) (by omega)).2
    rw [inv,length,ite_eq_left l,slope (!s) (by omega) l,
      inv,length,ite_eq_right (by omega : ¬ f i < b+1),ite_eq_left e] at z
    cases s <;> cases z
  have tail (i) (l : i < width u) : b+1 ≤ f (a+1+i) := by
    apply Nat.le_of_not_lt
    intro c
    obtain ⟨m,z⟩ := h.2 0 (a+1+i) (by omega) (by omega)
    rw [inv,length,ite_eq_right (by omega : ¬a+1+i < a+1),
      ite_eq_left (Nat.succ_pos _),inv,length,ite_eq_left c,slope (!s) m c] at z
    cases s <;> cases z
  refine ⟨?_,fun i => f (a+1+i) - (b+1),?_,?_⟩
  · have r := head a (by omega)
    have t := prior h a (by omega)
    omega
  · intro i l
    dsimp only
    have g := tail i l
    have q := h.1 (a+1+i) (by omega)
    omega
  intro i j l z
  obtain ⟨m,c⟩ := h.2 (a+1+i) (a+1+j) (by omega) (by omega)
  have g := tail i (by omega)
  have k := tail j z
  rw [inv,length,ite_eq_right (by omega : ¬a+1+j < a+1),
    ite_eq_right (by omega : ¬a+1+i < a+1),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
    inv,length,ite_eq_right (Nat.not_lt.mpr k),ite_eq_right (Nat.not_lt.mpr g)] at c
  exact ⟨by dsimp only;omega,c⟩

def layers : List Nat → Perm
  | [] => point
  | a::w => fork false (line true a) (layers w)

def code (j : Nat) (w : List Nat) := fork true (line false j) (layers w)

theorem reflect {x y} (h : Pattern (layers x) (layers y)) : Words.Fits x y := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => exact .nil
    | cons a x =>
      have c := short h
      rw [layers,layers,width,width,length] at c
      have p := positive (layers x)
      omega
  | cons b y ih =>
    cases x with
    | nil => exact Embeds.empty _
    | cons a x =>
      obtain ⟨f,e⟩ := h
      by_cases t : f 0 < b+1
      · obtain ⟨p,q⟩ := aligned (s:=false) (a:=a) (b:=b) (u:=layers x) (v:=layers y) e t
        exact .keep p (ih q)
      have z := intoRight (s:=false) (q:=line true b) (t:=layers y)
        (p:=layers (a::x)) e (by rw [length]; omega)
      exact .drop (ih ⟨_,z⟩)

theorem avoids {x i j k} (l : i < j) (m : j < k) (t : k < width (layers x))
    (e : inv (layers x) i j = false) : inv (layers x) i k = false := by
  induction x generalizing i j k with
  | nil => change k < 1 at t; omega
  | cons a x ih =>
    rw [layers,width,length] at t
    rw [layers,inv,length] at e ⊢
    by_cases r : j < a+1
    · rw [ite_eq_left r,slope true l r] at e
      cases e
    rw [ite_eq_right r] at e
    rw [ite_eq_right (by omega : ¬k < a+1)]
    by_cases p : i < a+1
    · rw [ite_eq_left p]
    rw [ite_eq_right p] at e ⊢
    exact ih (by omega) (by omega) (by omega) e

theorem forces {i j x y} (h : 0 < i) (p : Pattern (code i x) (code j y)) :
    i ≤ j ∧ Words.Fits x y := by
  obtain ⟨f,e⟩ := p
  by_cases t : f 0 < j+1
  · obtain ⟨l,r⟩ := aligned (s:=true) (a:=i) (b:=j) (u:=layers x) (v:=layers y) e t
    exact ⟨l,reflect r⟩
  have r := intoRight (s:=true) (q:=line false j) (t:=layers y)
    (p:=code i x) e (by rw [length]; omega)
  have len : i+1 < width (code i x) := by
    rw [code,width,length]; exact Nat.lt_add_of_pos_right (positive _)
  obtain ⟨l,b⟩ := r.2 0 1 (by decide) (by omega)
  obtain ⟨m,_⟩ := r.2 1 (i+1) (by omega) len
  have a := (r.2 0 (i+1) (by omega) len).2
  rw [code,inv,length,ite_eq_left (by omega : 1 < i+1),slope false (by decide : 0 < 1)
    (by omega : 1 < i+1)] at b
  rw [code,inv,length,ite_eq_right (Nat.lt_irrefl _),ite_eq_left (Nat.succ_pos _)] at a
  have z := avoids l m (r.1 _ len) b.symm
  exact False.elim (Bool.noConfusion (a.trans z))

end Orders

end
end TreeColors

/- ColorOrderScale.lean -/
namespace TreeColors
noncomputable section
namespace Orders
open Perm

/-- The array of values. In an upward join, translate the second
block. In a downward join, translate the first one. -/
def value : Perm → Nat → Nat
  | point,_ => 0
  | fork s u v,i =>
      if i < width u then value u i + (if s then width v else 0)
      else value v (i-width u) + (if s then 0 else width u)

theorem below {p i} (h : i < width p) : value p i < width p := by
  induction p generalizing i with
  | point => exact Nat.zero_lt_one
  | fork s a b x y =>
    rw [width] at h ⊢
    rw [value]
    by_cases t : i < width a
    · have l := x t
      rw [ite_eq_left t]; cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
    have l := y (show i-width a < width b by omega)
    rw [ite_eq_right t]; cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem ranks {p i j} (l : i < j) (t : j < width p) :
    if inv p i j then value p j < value p i else value p i < value p j := by
  induction p generalizing i j with
  | point => change j < 1 at t;omega
  | fork s a b x y =>
    rw [width] at t
    rw [inv,value,value]
    by_cases h : j < width a
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (show i < width a by omega)]
      have e := x l h
      split at e <;> split <;> first | omega | contradiction
    rw [ite_eq_right h,ite_eq_right h]
    by_cases m : i < width a
    · rw [ite_eq_left m,ite_eq_left m]
      have u := below m
      have v := below (show j-width a < width b by omega)
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    rw [ite_eq_right m,ite_eq_right m]
    have e := y (show i-width a < j-width a by omega) (by omega)
    split at e <;> split <;> first | omega | contradiction

theorem space {t x} (p : ∀ a ∈ x, a ≤ t) :
    width (layers x) ≤ 1 + (t+1)*x.length := by
  induction x with
  | nil => exact Nat.le_of_eq (by simp [layers,width])
  | cons a x ih =>
    have k := ih (fun _ e => p _ (List.mem_cons_of_mem _ e))
    have q := p a List.mem_cons_self
    rw [layers,width,length,List.length_cons,Nat.mul_succ]
    omega

theorem coding : Coding Words.Fits Words.Small Pattern Small code 0 := by
  constructor
  · intro t j x _ _ l s
    have q := Nat.le_trans (space s.2) (Nat.add_le_add_left (Nat.mul_le_mul_left _ s.1) _)
    rw [Small,code,width,length,Nat.pow_two,Nat.add_mul,Nat.mul_add]
    rw [Nat.add_mul] at q
    omega
  intro i j x y h _ p
  exact forces h p

theorem packed (n : Nat) : bank Words.run n n - n ≤ run n := by
  obtain ⟨x,e,_⟩ := pack coding (fun t => (Words.exactRun t).1) n n (Nat.zero_le _) (Nat.le_refl _)
  exact (exactRun n).2 _ ⟨x,e⟩

theorem lower {n} (p : 4 ≤ n) : repeatOp PlotScale.unit n n < run n :=
  Nat.lt_of_lt_of_le (PlotScale.manyBlocks (fun _ e => PlotScale.wordsGrow e) p
    (by omega : 0 < n)) (packed n)

end Orders

theorem twentyFifthLarge : 256 ≤ twentyFifthEntry :=
  Nat.le_trans twentyFourthLarge (Nat.le_of_lt twentyFifthWins)

namespace PlotScale
theorem twentySixthJump : repeatOp unit twentyFifthEntry twentyFifthEntry < twentySixthEntry :=
  Orders.lower (Nat.le_trans (by decide : 4 ≤ 256) twentyFifthLarge)
end PlotScale

theorem twentySixthWins : twentyFifthEntry < twentySixthEntry := by
  have h : 4 ≤ twentyFifthEntry := Nat.le_trans (by decide) twentyFifthLarge
  exact Nat.lt_trans (PlotScale.steps h (by omega : 0 < twentyFifthEntry))
    PlotScale.twentySixthJump


end
end TreeColors

/- ColorCanonical.lean -/
/-! A finite canonical Ramsey threshold. Any number of labels is
allowed. Equality of labels must come to mean agreement in exactly
a fixed set of positions. -/
namespace TreeColors
open Classical
noncomputable section
namespace KeySet
open Ramsey

def Label (r : Nat) (C : Paint) (f : Rate) := C (chunk r f)

def Rule (r : Nat) (C : Paint) (f : Rate) (I : Nat → Prop) (x y : Rate) :=
  (Label r C (f ∘ x) = Label r C (f ∘ y)) ↔
    ∀ i, i < r → I i → x i = y i

def Found (n r N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ f (demand n r f - 1) < N ∧
    ∃ I, ∀ x y, Increases x → Increases y →
      x (r-1) < demand n r f → y (r-1) < demand n r f → Rule r C f I x y

def Counter (n r N : Nat) := ∃ C, ¬Found n r N C
def run (n r : Nat) := peak (Counter n r)

end KeySet

def twentySeventhEntry := KeySet.run twentySixthEntry twentySixthEntry

namespace KeySet
open Ramsey

/-- Cover a finite list, including duplicates, by the first positions
of an increasing stream. -/
theorem cover (l : List Nat) :
    ∃ f, Increases f ∧ ∀ a ∈ l, ∃ i < l.length, f i = a := by
  induction l with
  | nil => exact ⟨id,increasingId,fun _ p => by cases p⟩
  | cons a l ih =>
    obtain ⟨f,p,e⟩ := ih
    by_cases d : ∃ i < l.length, f i = a
    · obtain ⟨i,t,rfl⟩ := d
      refine ⟨f,p,List.forall_mem_cons.mpr ⟨⟨i,Nat.lt_succ_of_lt t,rfl⟩,?_⟩⟩
      intro b m
      obtain ⟨j,u,g⟩ := e _ m
      exact ⟨j,Nat.lt_succ_of_lt u,g⟩
    obtain ⟨k,w,b⟩ := naturalsLeast (fun i => i = l.length ∨ a ≤ f i)
      ⟨l.length,.inl rfl⟩
    have m : k ≤ l.length := b _ (.inl rfl)
    have lo (i : Nat) (t : i < k) : f i < a :=
      Nat.lt_of_not_ge (fun z => Nat.not_le_of_lt t (b i (.inr z)))
    have hi (t : k < l.length) : a < f k :=
      Nat.lt_of_le_of_ne (w.resolve_left (by omega)) (fun z => d ⟨k,t,z.symm⟩)
    let g := fun i => if i < k then f i else if i = k then a
      else if k < l.length then f (i-1) else a+(i-k)
    have inc : Increases g := by
      apply increasesOfStep
      intro i
      unfold g
      by_cases u : i+1 < k
      · rw [ite_eq_left u,ite_eq_left (show i < k by omega)]
        exact p (Nat.lt_succ_self _)
      by_cases v : i+1 = k
      · rw [ite_eq_right u,ite_eq_left v,ite_eq_left (show i < k by omega)]
        exact lo _ (by omega)
      rw [ite_eq_right u,ite_eq_right v,ite_eq_right (by omega : ¬i < k)]
      by_cases t : i = k
      · subst i
        rw [ite_eq_left rfl]
        split
        · exact hi (by omega)
        omega
      rw [ite_eq_right t]
      by_cases s : k < l.length
      · rw [ite_eq_left s,ite_eq_left s]
        exact p (by omega)
      rw [ite_eq_right s,ite_eq_right s]
      omega
    refine ⟨g,inc,List.forall_mem_cons.mpr ⟨⟨k,Nat.lt_succ_of_le m,by simp [g]⟩,?_⟩⟩
    intro y h
    obtain ⟨i,l,rfl⟩ := e _ h
    by_cases u : i < k
    · exact ⟨i,Nat.lt_succ_of_lt l,ite_eq_left u⟩
    exact ⟨i+1,Nat.succ_lt_succ l,by simp [g,show ¬i+1<k by omega,show i+1 ≠ k by omega,
      show k < _ by exact Nat.lt_of_le_of_lt (Nat.le_of_not_lt u) l]⟩

theorem stable {A : Type} (test : A → Paint) (b : ∀ a z, test a z < 2) (k)
    (l : List A) :
    ∃ f, Increases f ∧ ∀ a ∈ l, ∀ x y, Increases x → Increases y →
      test a (chunk k (f ∘ x)) = test a (chunk k (f ∘ y)) := by
  induction l with
  | nil => exact ⟨id,increasingId,fun _ p => by cases p⟩
  | cons a l ih =>
    obtain ⟨g,h,u⟩ := ih
    obtain ⟨v,p,c,e⟩ := Ramsey.infinite k 2 (fun w => test a (w.map g)) (fun _ => b _ _)
    refine ⟨g ∘ v,compose h p,?_⟩
    intro t m x y s r
    rcases List.mem_cons.mp m with rfl|m
    · have a := (e x s).trans (e y r).symm
      rw [mapChunk,mapChunk] at a
      exact a
    exact u _ m _ _ (compose p s) (compose p r)

abbrev Mask := List Nat × List Nat

def test (C : Paint) (a : Mask) (z : List Nat) :=
  let read := fun i => z.getD i 0
  if C (a.1.map read) = C (a.2.map read) then 1 else 0

theorem atIndex {k i : Nat} (f : Rate) (l : i < k) : (chunk k f).getD i 0 = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [chunk,List.getD_cons_succ]
      exact ih _ (by omega)

theorem positions {l : List Nat} {f : Rate} {m : Nat}
    (b : ∀ a ∈ l, ∃ i < m, f i = a) :
    ∃ w : List Nat, w.length = l.length ∧ (∀ i ∈ w, i < m) ∧ w.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl,fun _ h => (by cases h),rfl⟩
  | cons a l ih =>
    obtain ⟨i,t,rfl⟩ := b _ List.mem_cons_self
    obtain ⟨w,e,h,rfl⟩ := ih (fun _ m => b _ (List.mem_cons_of_mem _ m))
    exact ⟨i::w,by simp,List.forall_mem_cons.mpr ⟨t,h⟩,rfl⟩

theorem recover {k : Nat} {w : List Nat} (a : ∀ i ∈ w, i < k) (x f : Rate) :
    w.map (fun i => (chunk k (f ∘ x)).getD i 0) = (w.map x).map f := by
  rw [List.map_map]
  exact List.map_congr_left (fun i e => atIndex _ (a i e))

def Stable (D : Rate → Nat) :=
  ∀ x y g, Increases g → (D (g ∘ x) = D (g ∘ y) ↔ D x = D y)

theorem thin (r : Nat) (C : Paint) :
    ∃ f, Increases f ∧ Stable (fun x => Label r C (f ∘ x)) := by
  let L := words (List.range (r+r)) r
  obtain ⟨f,p,h⟩ := stable (test C) (fun _ _ => by unfold test;dsimp only;split <;> decide)
    (r+r) (Duet.pairs L)
  refine ⟨f,p,?_⟩
  intro x y g inc
  obtain ⟨z,t,e⟩ := cover (chunk r x ++ chunk r y)
  rw [List.length_append,lengthChunk,lengthChunk] at e
  obtain ⟨u,a,b,c⟩ := positions (l:=chunk r x) (fun _ m => e _ (List.mem_append_left _ m))
  obtain ⟨v,d,q,w⟩ := positions (l:=chunk r y) (fun _ m => e _ (List.mem_append_right _ m))
  have left : u ∈ L := wordsMem (Nat.le_of_eq (a.trans (lengthChunk _ _)))
    (fun _ m => List.mem_range.mpr (b _ m))
  have right : v ∈ L := wordsMem (Nat.le_of_eq (d.trans (lengthChunk _ _)))
    (fun _ m => List.mem_range.mpr (q _ m))
  have s := h _ (Duet.pair left right) _ _ (compose inc t) t
  have eq (k : List Nat) : k.map (g ∘ z) = (k.map z).map g := List.map_map.symm
  simp only [test,recover b,recover q,eq,c,w,mapChunk] at s
  change (Label r C (f ∘ g ∘ x) = Label r C (f ∘ g ∘ y)) ↔ _
  unfold Label
  split at s <;> split at s <;> simp_all only [iff_self,reduceCtorEq]

end KeySet

end
end TreeColors

/- ColorCoordinates.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace KeySet
open Ramsey

/-- Insert one gap, either just before coordinate i or just after it. -/
def skip (a : Nat) : Rate := fun j => if j < a then j else j+1
def Essential (D : Rate → Nat) (i : Nat) := D (skip (i+1)) ≠ D (skip i)
def Local (r : Nat) (D : Rate → Nat) := ∀ x y, Agree r x y → D x = D y

theorem place {r i : Nat} {x y : Rate} (a : Increases x) (b : Increases y)
    (e : ∀ j, j < r → j ≠ i → x j = y j) (l : x i < y i) :
    ∃ g, Increases g ∧ Agree r (g ∘ skip (i+1)) x ∧ Agree r (g ∘ skip i) y := by
  let g := fun k => if k ≤ i then x k else y (k-1)
  have t : Increases g := by
    apply increasesOfStep
    intro j
    by_cases w : j < i
    · simp only [g,ite_eq_left (by omega : j ≤ i),ite_eq_left (by omega : j+1 ≤ i)]
      exact a (Nat.lt_succ_self _)
    by_cases u : j = i
    · subst j;simpa [g,show ¬i+1 ≤ i by omega] using l
    simp only [g,ite_eq_right (by omega : ¬j ≤ i),ite_eq_right (by omega : ¬j+1 ≤ i)]
    exact b (by omega)
  refine ⟨g,t,?_,?_⟩
  · intro j p
    by_cases w : j < i+1
    · simp [skip,w,g,show j ≤ i by omega]
    simp [skip,w,g,show ¬j+1 ≤ i by omega,e j p (by omega)]
  intro j p
  by_cases w : j < i
  · simp [skip,w,g,show j ≤ i by omega,e j p (by omega)]
  simp [skip,w,g,show ¬j+1 ≤ i by omega]

theorem oneChange {D : Rate → Nat} {r i x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) (e : ∀ j, j < r → j ≠ i → x j = y j)
    (l : x i < y i) : D x = D y ↔ ¬Essential D i := by
  obtain ⟨g,t,p,h⟩ := place a b e l
  rw [← q _ _ p,← q _ _ h,d _ _ _ t]
  simp [Essential]

theorem flexible {D : Rate → Nat} {r i x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) (e : ∀ j, j < r → j ≠ i → x j = y j)
    (u : ¬Essential D i) : D x = D y := by
  rcases Nat.lt_trichotomy (x i) (y i) with l|l|l
  · exact (oneChange d q a b e l).mpr u
  · apply q;intro j t
    by_cases h : j = i
    · rw [h];exact l
    exact e _ t h
  exact ((oneChange d q b a (fun j t ne => (e j t ne).symm) l).mpr u).symm

def stretch (c : Nat) (v : Nat) (i : Nat) := if i = v then 2*i+c else 2*i

theorem rises {c v} (l : c ≤ 1) : Increases (stretch c v) := by
  intro i j h
  simp only [stretch]
  split <;> split <;> omega

/-- If an essential entry moved upwards, its old value must occur at
an earlier essential index on the other side. Iterating is impossible. -/
theorem forced {D : Rate → Nat} {r x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) (h : D x = D y) (i : Nat)
    (l : i < r) (p : Essential D i) : y i ≤ x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply Nat.le_of_not_lt
    intro u
    let f := stretch 0 (x i)
    let g := stretch 1 (x i)
    have s : Increases f := rises (by decide)
    have t : Increases g := rises (by decide)
    have off (v : Nat) (m : v ≠ x i) : f v = g v := by simp [f,g,stretch,m]
    have same : D (f ∘ y) = D (g ∘ y) := by
      by_cases e : ∃ j < r, y j = x i
      · obtain ⟨j,e,z⟩ := e
        have w : j < i := reflect b (z ▸ u)
        apply flexible (i:=j) d q (compose s b) (compose t b)
        · intro k _ ne
          apply off
          intro r
          have v := r.trans z.symm
          rcases Nat.lt_trichotomy k j with g|g|g
          · exact Nat.ne_of_lt (b g) v
          · exact ne g
          exact Nat.ne_of_lt (b g) v.symm
        intro m
        have c := ih j w e m
        have v := a w
        omega
      exact q _ _ (fun j r => off _ (fun z => e ⟨j,r,z⟩))
    have eq : D (f ∘ x) = D (g ∘ x) :=
      ((d x y f s).mpr h).trans (same.trans ((d x y g t).mpr h).symm)
    have step : (f ∘ x) i < (g ∘ x) i := by simp [f,g,stretch]
    have z : ∀ j, j < r → j ≠ i → (f ∘ x) j = (g ∘ x) j := by
      intro j _ r
      apply off
      rcases Nat.lt_trichotomy j i with v|v|v
      · exact Nat.ne_of_lt (a v)
      · exact False.elim (r v)
      exact Ne.symm (Nat.ne_of_lt (a v))
    exact ((oneChange d q (compose s a) (compose t a) z step).mp eq) p

/-- Replace entries from left to right by smaller target entries. -/
theorem reduce {D : Rate → Nat} {r x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) (m : ∀ i, y i ≤ x i)
    (h : ∀ i, i < r → Essential D i → x i = y i) : D x = D y := by
  let z := fun k i => if i < k then y i else x i
  have inc (k) : Increases (z k) := by
    intro i j l
    unfold z
    split <;> split
    · exact b l
    · exact Nat.lt_of_le_of_lt (m i) (a l)
    · omega
    exact a l
  have u (k) (e : k ≤ r) : D x = D (z k) := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      rw [ih (by omega)]
      have same (j) (_ : j < r) (t : j ≠ k) : z k j = z (k+1) j := by
        unfold z;split <;> split <;> first | rfl | omega
      by_cases w : Essential D k
      · apply q
        intro j p
        by_cases l : j = k
        · subst j;simp [z,h k (by omega) w]
        exact same j p l
      exact flexible d q (inc k) (inc (k+1)) same w
  exact (u r (Nat.le_refl _)).trans (q _ _ (fun i l => ite_eq_left l))

theorem criterion {D : Rate → Nat} {r x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) :
    D x = D y ↔ ∀ i, i < r → Essential D i → x i = y i := by
  constructor
  · exact fun h i l p => Nat.le_antisymm (forced d q b a h.symm i l p) (forced d q a b h i l p)
  intro h
  let z := fun j => min (x j) (y j)
  have u : Increases z := by
    intro i j l
    have r := a l
    have t := b l
    unfold z;omega
  have e : D x = D z := reduce d q a u (fun _ => Nat.min_le_left ..)
    (fun i l p => by simp [z,h i l p])
  exact e.trans (reduce d q b u (fun _ => Nat.min_le_right ..)
    (fun i l p => by simp [z,h i l p])).symm

theorem sameChunk {r x y} (h : Agree r x y) : chunk r x = chunk r y := by
  induction r generalizing x y with
  | zero => rfl
  | succ r ih =>
    rw [chunk,chunk,h 0 (Nat.succ_pos _)]
    exact congrArg _ (ih (fun i e => h (i+1) (Nat.succ_lt_succ e)))

theorem erdosRado (r : Nat) (C : Paint) :
    ∃ f, Increases f ∧ ∃ I, ∀ x y, Increases x → Increases y → Rule r C f I x y := by
  obtain ⟨f,p,h⟩ := thin r C
  let D := fun x => Label r C (f ∘ x)
  have q : Local r D := by
    intro x y h
    unfold D Label
    rw [← mapChunk,← mapChunk,sameChunk h]
  exact ⟨f,p,Essential D,fun _ _ a b => criterion h q a b⟩

end KeySet

end
end TreeColors

/- ColorNames.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace KeySet
open Ramsey

/-- Rename colours by the least code of any word of that colour.
Each entry of the resulting table has its own finite bound. -/
def serial : List Nat → Nat
  | [] => 0
  | a::w => (a + serial w)^2 + a + 1

theorem intervals {a b c d : Nat} (h : a+b < c+d) :
    (a+b)^2+a+1 < (c+d)^2+c+1 := by
  have l := Nat.mul_le_mul h h
  rw [Nat.succ_mul,Nat.mul_succ] at l
  rw [Nat.pow_two,Nat.pow_two];omega

theorem serialUnique {x y} (h : serial x = serial y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [serial] at *
  | cons a x ih =>
    cases y with
    | nil => simp [serial] at h
    | cons b y =>
      rw [serial,serial] at h
      have e : a+serial x = b+serial y := by
        rcases Nat.lt_trichotomy (a+serial x) (b+serial y) with z|z|z
        · exact False.elim (Nat.ne_of_lt (intervals z) h)
        · exact z
        exact False.elim (Nat.ne_of_lt (intervals z) h.symm)
      rw [e] at h
      have f : a = b := by omega
      rw [f,ih (by omega : serial x = serial y)]

def rename (C : Paint) : Paint :=
  fun w => minimum (fun k => ∃ v, serial v = k ∧ C v = C w)

theorem tag (C : Paint) (w : List Nat) :
    (∃ v, serial v = rename C w ∧ C v = C w) ∧ rename C w ≤ serial w := by
  have s := minimumSpec (P:=fun k => ∃ v, serial v = k ∧ C v = C w) ⟨_,w,rfl,rfl⟩
  exact ⟨s.1,s.2 _ ⟨w,rfl,rfl⟩⟩

theorem renamed {C : Paint} {u v} : rename C u = rename C v ↔ C u = C v := by
  constructor
  · intro h
    obtain ⟨x,b,r⟩ := (tag C u).1
    obtain ⟨y,c,q⟩ := (tag C v).1
    have w := serialUnique (b.trans (h.trans c.symm))
    rw [← r,w,q]
  intro h; unfold rename;rw [h]

theorem finiteMenu (l : List (List Nat)) :
    ∃ L : List Paint, ∀ C, clip l (rename C) ∈ L := by
  obtain ⟨v,e⟩ := Machine.boundOn l (fun x k => serial x = k)
    (fun _ _ _ a h => a.symm.trans h)
  obtain ⟨L,h⟩ := tables l (v+1)
  refine ⟨L,fun C => ?_⟩
  let F := clip l (rename C)
  have t : clip l F = F := by
    funext w
    by_cases b : w ∈ l <;> simp [F,clip,b]
  have a : ∀ w, F w < v+1 := by
    intro w
    unfold F clip
    split
    · exact Nat.lt_succ_of_le (Nat.le_trans (tag _ _).2 (e _ (by assumption) _ rfl))
    exact Nat.succ_pos _
  have w := h _ a
  rw [t] at w
  exact w

def Prefix (n r N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, X i = clip (tuples r i) (rename C)) ∧
    ¬ Found n r N (observe r X)

theorem menus {r} (p : 0 < r) (n : Nat) : Menus (Prefix n r) := by
  constructor
  · intro k m x y le e t
    constructor
    · intro i l
      rw [← e i l]
      exact t.1 i (by omega)
    rintro ⟨f,a,l,I,g⟩
    apply t.2
    refine ⟨f,a,Nat.lt_of_lt_of_le l le,I,?_⟩
    have same (w) (b : w (r-1) < demand n r f) :
        Label r (observe r x) (f ∘ w) = Label r (observe r y) (f ∘ w) := by
      unfold Label observe
      rw [endChunk p]
      have u : (f ∘ w) (r-1) < k := Nat.lt_of_le_of_lt (weak a (by omega)) l
      rw [e _ u]
    intro u v s h b c
    unfold Rule
    rw [same u b,same v c]
    exact g u v s h b c
  intro i
  obtain ⟨L,b⟩ := finiteMenu (tuples r i)
  refine ⟨L,?_⟩
  intro m x l t
  obtain ⟨C,w⟩ := t.1 _ l
  rw [w];exact b C

theorem project {r n N : Nat} (p : 0 < r) (t : Counter n r N) :
    ∃ X, Prefix n r N X := by
  obtain ⟨C,b⟩ := t
  let X := fun i => clip (tuples r i) (rename C)
  refine ⟨X,fun _ _ => ⟨C,rfl⟩,?_⟩
  rintro ⟨f,a,l,I,g⟩
  apply b
  refine ⟨f,a,l,I,?_⟩
  have same (w) (h : Increases w) :
      Label r (observe r X) w = rename C (chunk r w) := by
    have v : chunk r w ∈ tuples r (w (r-1)) :=
      wordsMem (Nat.le_of_eq (lengthChunk _ _)) (fun _ e => List.mem_range.mpr
        (Nat.lt_succ_of_le (leChunk h _ e)))
    unfold Label observe X
    rw [endChunk p]
    exact ite_eq_left v
  intro u v s t d e
  have q := g u v s t d e
  unfold Rule at q
  rw [same _ (compose a s),same _ (compose a t),renamed] at q
  exact q

theorem exactRun {n r} (p : 0 < r) : Peak (Counter n r) (run n r) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n r N := by
    intro u
    have many (j) : ∃ m ≥ j, ∃ X, Prefix n r m X := by
      obtain ⟨m,e,q⟩ := u j
      exact ⟨m,e,project p q⟩
    obtain ⟨X,q⟩ := compactPlay (menus p n) many
    obtain ⟨f,a,I,h⟩ := erdosRado r (observe r X)
    exact (q (f (demand n r f-1)+1)).2 ⟨f,a,Nat.lt_succ_self _,I,
      fun x y l b _ _ => h x y l b⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun ⟨_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

end KeySet

end
end TreeColors

/- ColorKeyScale.lean -/
namespace TreeColors
noncomputable section
namespace KeySet
open Ramsey

theorem room {l : List Nat} {k} {f : Rate} (b : ∀ i, i < k → f i ∈ l)
    (u : ∀ i j, i < k → j < k → f i = f j → i = j) : k ≤ l.length := by
  induction k generalizing f l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := b k (Nat.lt_succ_self _)
    have t : k ≤ (l.erase (f k)).length := by
      apply ih (f:=f)
      · intro i e
        have d : f i ≠ f k := fun z => Nat.ne_of_lt e (u i k (by omega) (by omega) z)
        exact (List.mem_erase_of_ne d).mpr (b i (by omega))
      exact fun i j a p => u i j (by omega) (by omega)
    have z := List.length_pos_of_mem h
    rw [List.length_erase_of_mem h] at t
    omega

theorem constant {n r N C} (p : 0 < r) (b : ∀ w, C w < n)
    (h : Found n r N C) : Large n r N C := by
  obtain ⟨f,a,c,I,g⟩ := h
  let shift := fun (i j : Nat) => i+j
  have step (i) : Increases (shift i) := fun _ _ t => Nat.add_lt_add_left t _
  have bound {i} (t : i < n+1) : shift i (r-1) < demand n r f := by
    unfold shift demand;omega
  have miss (m) (l : m < r) : ¬ I m := by
    intro e
    let A := fun i => Label r C (f ∘ shift i)
    have d : n+1 ≤ (List.range n).length := by
      apply room (f:=A)
      · exact fun _ _ => List.mem_range.mpr (b _)
      intro i j v w z
      have u := (g _ _ (step i) (step j) (bound v) (bound w)).mp z m l e
      exact Nat.add_right_cancel u
    rw [List.length_range] at d
    omega
  refine ⟨f,a,c,Label r C (f ∘ shift 0),?_⟩
  intro z t w
  exact (g _ _ t (step 0) w (bound (Nat.succ_pos _))).mpr
    (fun _ l s => False.elim (miss _ l s))

theorem embeds {n r} (a : 0 < n) (b : 0 < r) :
    Ramsey.run n r n ≤ run n r := by
  obtain ⟨C,h,e⟩ := (Ramsey.exactRun (n:=n) b a).1
  exact (exactRun b).2 _ ⟨C,fun p => e (constant b h p)⟩

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < run n n :=
  Nat.lt_of_lt_of_le (Vectors.above _ h) (Nat.le_trans
    (Ramsey.fromVector (by omega : 0 < n) (by omega : 2 ≤ n))
    (embeds (by omega : 0 < n) (by omega : 0 < n)))

end KeySet

theorem twentySixthLarge : 256 ≤ twentySixthEntry :=
  Nat.le_trans twentyFifthLarge (Nat.le_of_lt twentySixthWins)

namespace PlotScale
theorem twentySeventhJump : unit twentySixthEntry < twentySeventhEntry :=
  KeySet.lower (Nat.le_trans (by decide : 4 ≤ 256) twentySixthLarge)
end PlotScale

theorem twentySeventhWins : twentySixthEntry < twentySeventhEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentySixthLarge)) PlotScale.twentySeventhJump


end
end TreeColors

/- ColorFront.lean -/
/-! Ramsey theory with no fixed arity. A well-founded decision tree
reads a finite, input-dependent prefix of any infinite sequence. -/
namespace TreeColors
open Classical
noncomputable section
namespace Front
open Ramsey

inductive Reader
  | endHere
  | ask (child : Nat → Reader)
open Reader

def append : Reader → Reader → Reader
  | endHere,t => t
  | ask h,t => ask (fun a => append (h a) t)

def many (t : Reader) : Nat → Reader
  | 0 => endHere
  | k+1 => append (many t k) t

def one := ask (fun _ => endHere)
def grow (t : Reader) := ask (fun a => many t (a+1))
def diag (t : Reader) := ask (fun a => repeatOp grow a t)
def block := diag (diag one)

/-- First unread position, for a reader started at i. -/
def reach : Reader → Rate → Nat → Nat
  | endHere,_,i => i
  | ask h,x,i => reach (h (x i)) x (i+1)

def sample (t : Reader) (x : Rate) := chunk (reach t x 0) x
def length (n : Nat) (f : Rate) := reach (many block (n+2)) f 0

def Found (n N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ n ≤ f 0 ∧ f (length n f - 1) < N ∧
    ∃ c, ∀ g, Increases g → g (reach block (f ∘ g) 0 - 1) < length n f →
      C (sample block (f ∘ g)) = c

def Counter (n N : Nat) := ∃ C, (∀ w, C w < n) ∧ ¬Found n N C
def run (n : Nat) := peak (Counter n)

end Front

def twentyEighthEntry := Front.run twentySeventhEntry

namespace Front
open Ramsey Reader

theorem chain (s t x i) : reach (append s t) x i = reach t x (reach s x i) := by
  induction s generalizing i with
  | endHere => rfl
  | ask f ih => exact ih (x i) (i+1)

theorem iter (t x k i) : reach (many t k) x i = repeatOp (reach t x) k i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [many,chain,ih,repeatOp]

theorem later (t x i) : i ≤ reach t x i := by
  induction t generalizing i with
  | endHere => exact Nat.le_refl _
  | ask f ih => exact Nat.le_trans (Nat.le_succ i) (ih (x i) (i+1))

theorem reads (x i) : i < reach block x i :=
  later _ x (i+1)

theorem slide (t x a b) : reach t x (a+b) = a + reach t (fun i => x (a+i)) b := by
  induction t generalizing b with
  | endHere => rfl
  | ask f ih => exact ih (x (a+b)) (b+1)

theorem starts (h x) :
    sample (ask h) x = x 0 :: sample (h (x 0)) (fun i => x (i+1)) := by
  have a : reach (ask h) x 0 = reach (h (x 0)) (fun i => x (i+1)) 0+1 := by
    have l := slide (h (x 0)) x 1 0
    rw [Nat.add_comm 1 (reach ..)] at l
    simp only [Nat.add_comm 1] at l
    exact l
  rw [sample,a,chunk,sample]

def Homogeneous (t : Reader) (C : Paint) (f : Rate) :=
  ∃ c, ∀ g, Increases g → C (sample t (f ∘ g)) = c

def Complete (t : Reader) := ∀ d (C : Paint), (∀ w, C w < d) →
  ∀ s : Stream, ∃ f, Increases f ∧ Homogeneous t C (s.val ∘ f)

def Refine (t : Nat → Reader) (C : Paint) (s z : Stream) :=
  s.val 0 < z.val 0 ∧ (∀ i, ∃ j, s.val j = z.val i) ∧
  ∀ g, Increases g →
    C (s.val 0 :: sample (t (s.val 0)) (z.val ∘ g)) =
    C (s.val 0 :: sample (t (s.val 0)) z.val)

theorem chooseTail {t : Nat → Reader} (h : ∀ a, Complete (t a)) {d C}
    (b : ∀ w, C w < d) (s : Stream) : ∃ z, Refine t C s z := by
  let tail := fun i => s.val (i+1)
  have e : Increases tail := fun i j l => s.property (Nat.succ_lt_succ l)
  obtain ⟨g,p,c,v⟩ := h (s.val 0) d (fun w => C (s.val 0::w)) (fun _ => b _) ⟨tail,e⟩
  exact ⟨⟨tail ∘ g,compose e p⟩,s.property (Nat.succ_pos (g 0)),
    fun i => ⟨_,rfl⟩,fun x a => (v x a).trans (v id increasingId).symm⟩

/-- Infinite Ramsey theorem for all well-founded readers. -/
theorem infinite (t : Reader) : Complete t := by
  induction t with
  | endHere =>
    intro d C b s
    exact ⟨id,increasingId,C [],fun _ _ => rfl⟩
  | ask t ih =>
    intro d C b s
    let z : Nat → Stream := Nat.rec s (fun _ a => choose (chooseTail ih b a))
    have step (i) : Refine t C (z i) (z (i+1)) := choose_spec (chooseTail ih b (z i))
    let x := fun i => (z i).val 0
    have xi : Increases x := increasesOfStep (fun i => (step i).1)
    have reachZ (i j) (l : i ≤ j) : ∀ a, ∃ u, (z i).val u = (z j).val a := by
      induction l with
      | refl => exact fun a => ⟨_,rfl⟩
      | @step j _ e =>
        intro a
        obtain ⟨m,h⟩ := (step j).2.1 a
        obtain ⟨r,u⟩ := e m
        exact ⟨r,u.trans h⟩
    let paint := fun i => C (x i :: sample (t (x i)) (z (i+1)).val)
    have fixColor (g : Rate) (l : Increases g) : C (sample (ask t) (x ∘ g)) = paint (g 0) := by
      let u := z (g 0+1)
      have w (j) : ∃ i, u.val i = x (g (j+1)) :=
        reachZ (g 0+1) (g (j+1)) (l (Nat.succ_pos _)) 0
      obtain ⟨e,h⟩ := Classical.axiomOfChoice w
      have inc : Increases e := by
        intro a b q
        apply reflect u.property
        rw [h,h]
        exact xi (l (Nat.succ_lt_succ q))
      have eq : (fun i => (x ∘ g) (i+1)) = u.val ∘ e :=
        funext (fun i => (h i).symm)
      rw [starts,eq]
      exact (step (g 0)).2.2 e inc
    obtain ⟨f,p,c,e⟩ := infiniteFiber paint (fun _ => b _)
    have inS (i) : ∃ j, s.val j = x (f i) := reachZ 0 (f i) (Nat.zero_le _) 0
    obtain ⟨u,w⟩ := Classical.axiomOfChoice inS
    have up : Increases u := by
      intro i j l
      apply reflect s.property
      rw [w,w]
      exact xi (p l)
    refine ⟨u,up,c,fun g a => ?_⟩
    have key : (s.val ∘ u) ∘ g = x ∘ (f ∘ g) := funext (fun i => w (g i))
    rw [key]
    exact (fixColor (f ∘ g) (compose p a)).trans (e _)

end Front

end
end TreeColors

/- ColorFrontLimit.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Front
open Ramsey

def last (w : List Nat) := w.getD (w.length-1) 0
def display (X : Nat → Paint) : Paint := fun w => X (last w) w
def piece (i) (C : Paint) := clip (tuples (i+1) i) C

def Prefix (n N) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < n) ∧ X i = piece i C) ∧
    ¬Found n N (display X)

theorem edge (w) : last (sample block w) = w (reach block w 0 - 1) := by
  unfold last sample
  rw [lengthChunk,endChunk (reads w 0)]

theorem menus (n) : Menus (Prefix n) := by
  constructor
  · intro k m x y le e t
    constructor
    · intro i l
      rw [← e i l]
      exact t.1 i (by omega)
    rintro ⟨f,a,h,l,c,g⟩
    apply t.2
    refine ⟨f,a,h,Nat.lt_of_lt_of_le l le,c,?_⟩
    intro z u b
    have r : last (sample block (f ∘ z)) < k := by
      rw [edge]
      exact Nat.lt_of_le_of_lt (weak a (by omega)) l
    unfold display
    rw [e _ r]
    exact g z u b
  intro i
  obtain ⟨L,h⟩ := tables (tuples (i+1) i) n
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,b,e⟩ := p.1 i l
  rw [e]; exact h _ b

theorem order {f} (p : Increases f) (i) : f 0 + i ≤ f i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (p (Nat.lt_succ_self _))

theorem fits {x : Rate} (h : Increases x) :
    sample block x ∈ tuples (last (sample block x)+1) (last (sample block x)) := by
  rw [edge]
  apply wordsMem
  · rw [sample,lengthChunk]
    have v := order h (reach block x 0 - 1)
    omega
  exact fun _ a => List.mem_range.mpr (Nat.lt_succ_of_le (leChunk h _ a))

theorem project {n N} (p : Counter n N) : ∃ X, Prefix n N X := by
  obtain ⟨C,b,v⟩ := p
  let X := fun i => piece i C
  refine ⟨X,fun i _ => ⟨C,b,rfl⟩,?_⟩
  rintro ⟨f,a,h,l,c,g⟩
  apply v
  refine ⟨f,a,h,l,c,?_⟩
  intro z u r
  have t := g z u r
  unfold display X piece clip at t
  rwa [ite_eq_left (fits (compose a u))] at t

theorem exactRun {n} (p : 0 < n) : Peak (Counter n) (run n) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n N := by
    intro u
    have manyX (j : Nat) : ∃ m ≥ j, ∃ X, Prefix n m X := by
      obtain ⟨m,e,q⟩ := u j
      exact ⟨m,e,project q⟩
    obtain ⟨X,h⟩ := compactPlay (menus n) manyX
    have b (w) : display X w < n := by
      obtain ⟨C,c,e⟩ := (h (last w+1)).1 (last w) (Nat.lt_succ_self _)
      unfold display
      rw [e]
      unfold piece clip;split
      · exact c _
      exact p
    let s : Stream := ⟨fun i => n+i,fun _ _ l => Nat.add_lt_add_left l _⟩
    obtain ⟨g,a,c,v⟩ := infinite block n _ b s
    let f := s.val ∘ g
    exact (h (f (length n f-1)+1)).2 ⟨f,compose s.property a,Nat.le_add_right ..,
      Nat.lt_succ_self _,c,fun _ r _ => v _ r⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => p,fun ⟨_,_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

end Front

end
end TreeColors

/- ColorGrowth.lean -/
namespace TreeColors
noncomputable section
namespace Front
open PlotScale

def Prices (n : Nat) (f : Rate) (t : Reader) (a : Rate) :=
  ∀ x i, 4 ≤ x → x ≤ n+i → x < a x ∧ a x ≤ n+reach t f i

theorem tally {n f t a} (h : Prices n f t a) {x i j k}
    (u : 4 ≤ x) (e : x ≤ n+i) (p : k ≤ j) :
    repeatOp a k x ≤ n + reach (many t j) f i := by
  have b (r) : 4 ≤ repeatOp a r x ∧ repeatOp a r x ≤ n + reach (many t r) f i := by
    induction r with
    | zero => exact ⟨u,e⟩
    | succ r ih =>
      rw [many,chain,repeatOp]
      obtain ⟨s,q⟩ := h _ _ ih.1 ih.2
      exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt s),q⟩
  induction p with
  | refl => exact (b k).2
  | step _ ih =>
    rw [many,chain]
    exact Nat.le_trans ih (Nat.add_le_add_left (later _ _ _) _)

theorem budget {n f} (l : Increases f) (s : n ≤ f 0) (i : Nat) : n+i ≤ f i :=
  Nat.le_trans (Nat.add_le_add_right s i) (order l i)

theorem finiteLevels {n f} (l : Increases f) (s : n ≤ f 0) (d : Nat) :
    Prices n f (repeatOp grow d one) (Vectors.finish d) := by
  induction d with
  | zero => exact fun _ _ _ e => ⟨Nat.lt_succ_self _,Nat.succ_le_succ e⟩
  | succ d ih =>
    intro x i u e
    have m := budget l s i
    refine ⟨Vectors.further _ _,?_⟩
    rw [Vectors.finish,repeatOp,grow,reach]
    exact tally ih u (by omega) (by omega)

theorem first {n f} (l : Increases f) (s : n ≤ f 0) :
    Prices n f (diag one) unit := by
  intro x i u e
  have m := budget l s i
  refine ⟨rise u,?_⟩
  rw [diag,reach]
  have q := (finiteLevels l s (f i) x (i+1) u (by omega)).2
  have v := Vectors.scale u (x-2) (f i-x) x x (Nat.le_refl _) (Nat.le_refl _)
  rw [show f i-x+(x-2)+2 = f i by omega] at v
  exact Nat.le_trans v q

theorem more {n f} (l : Increases f) (s : n ≤ f 0) (d : Nat) :
    Prices n f (repeatOp grow d (diag one)) (Stair.layer d) := by
  induction d with
  | zero => exact first l s
  | succ d ih =>
    intro x i u e
    have m := budget l s i
    refine ⟨Stair.grows _ _ u,?_⟩
    rw [Stair.layer,repeatOp,grow,reach]
    exact tally ih u (by omega) (by omega)

def speed (x : Nat) := Stair.layer x x


theorem second {n f} (l : Increases f) (s : n ≤ f 0) :
    Prices n f block speed := by
  intro x i u e
  have m := budget l s i
  refine ⟨Stair.grows _ _ u,?_⟩
  rw [block,diag,reach]
  exact Nat.le_trans (Stair.higher u (by omega : x ≤ f i))
    (more l s (f i) x (i+1) u (by omega)).2
theorem largeStep {t} (h : 4 ≤ t) : t+t ≤ speed t := by
  have u : Stair.layer 1 t ≤ speed t := Stair.higher h (by omega : 1 ≤ t)
  exact Nat.le_trans (Stair.iterUp (f:=unit) (fun _ a => rise a) h t) u


def cut (n j : Nat) := repeatOp (repeatOp speed n) j n
def gain (n : Nat) := cut n n
def tint (n x : Nat) := peak (fun j => j < n ∧ cut n j ≤ max n x)
def dye (n : Nat) : Ramsey.Paint := fun w => tint n (w.getD 0 0)

theorem cutUp {n} (h : 4 ≤ n) (j) : n ≤ cut n j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have t := Stair.iterUp (f:=speed) (fun x a => Stair.grows x x a)
      (Nat.le_trans h ih) n
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ n) t)

theorem chosen {n} (h : 4 ≤ n) (x) :
    Peak (fun j => j < n ∧ cut n j ≤ max n x) (tint n x) :=
  hasPeak (b:=n) (fun _ t => Nat.le_of_lt t.1) ⟨0,by omega,Nat.le_max_left _ _⟩

theorem colorAt (n) (x) : dye n (sample block x) = tint n (x 0) := by
  unfold dye sample
  rw [KeySet.atIndex _ (reads _ _)]

def pivot (n) (f : Rate) := reach (many block n) f 0
def jump (n) (f : Rate) := fun i => pivot n f + i

theorem compare {n f} {c} (h0 : 4 ≤ n) (h : ∀ g, Increases g →
    g (reach block (f ∘ g) 0 - 1) < length n f → dye n (sample block (f ∘ g)) = c) :
    tint n (f 0) = tint n (f (pivot n f)) := by
  have e : length n f = reach block f (reach block f (pivot n f)) := by
    unfold length
    rw [many,chain,many,chain]
    rfl
  have z := reads f (pivot n f)
  have v := reads f (reach block f (pivot n f))
  have u : reach block f 0 ≤ pivot n f ∨ n = 0 := by
    cases n with
    | zero => exact .inr rfl
    | succ n =>
      left
      unfold pivot
      rw [iter,Vectors.turn]
      have t := later (many block n) f (reach block f 0)
      rwa [iter] at t
  have w : reach block f 0 - 1 < length n f := by
    rcases u with t|t
    · omega
    omega
  have a := h id Ramsey.increasingId w
  have m : pivot n f + reach block (f ∘ jump n f) 0 = reach block f (pivot n f) :=
    (slide block f (pivot n f) 0).symm
  have b := h (jump n f) (fun _ _ l => Nat.add_lt_add_left l _)
    (by change pivot n f + _ < _;omega)
  rw [colorAt] at a b
  exact a.trans b.symm

theorem high {n f} (h : 4 ≤ n) (l : Increases f) (s : n ≤ f 0)
    (p : tint n (f 0) = tint n (f (pivot n f))) :
    gain n ≤ f 0 + pivot n f := by
  let c := tint n (f 0)
  have x : c < n ∧ cut n c ≤ max n (f 0) := (chosen h _).1
  have q := cutUp h c
  have d : cut n (c+1) ≤ f 0 + pivot n f :=
    tally (second l (Nat.le_refl _)) (Nat.le_trans h q) (i:=0) (by change cut n c ≤ f 0 + 0;omega) (Nat.le_refl n)
  have r := order l (pivot n f)
  have last : c+1 = n := by
    by_cases a : c+1 < n
    · have w : c+1 ≤ c := Nat.le_trans
        ((chosen h (f (pivot n f))).2 _ ⟨a,by omega⟩) (Nat.le_of_eq p.symm)
      omega
    omega
  rw [last] at d
  exact d

theorem gainFormula (n) : gain n = repeatOp speed (n*n) n := by
  unfold gain cut
  rw [repeatMul]

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (gain n) n < run n := by
  apply (exactRun (by omega : 0 < n)).2
  refine ⟨dye n,fun _ => (chosen h _).1.1,?_⟩
  rintro ⟨f,l,s,b,c,g⟩
  have t : n ≤ gain n := cutUp h n
  have v : 4 ≤ gain n := by omega
  have a : repeatOp unit (gain n) n ≤ speed (gain n) :=
    Nat.le_trans (iterMono h t _)
      (Stair.higher (r:=1) v (by omega : 1 ≤ gain n))
  have u := largeStep v
  have w := largeStep (by omega : 4 ≤ speed (gain n))
  have p := high h l s (compare h g)
  have y : speed (speed (gain n)) ≤ f 0 + length n f := by
    unfold length
    rw [many,chain,many,chain]
    have z := second l (Nat.le_refl _) _ _ v p
    exact (second l (Nat.le_refl _) _ _ (Nat.le_trans v (Nat.le_of_lt z.1)) z.2).2
  have q := order l (length n f - 1)
  omega

end Front


theorem twentySeventhLarge : 256 ≤ twentySeventhEntry :=
  Nat.le_trans twentySixthLarge (Nat.le_of_lt twentySeventhWins)

namespace PlotScale
theorem twentyEighthJump : repeatOp unit (Front.gain twentySeventhEntry) twentySeventhEntry < twentyEighthEntry :=
  Front.lower (Nat.le_trans (by decide : 4 ≤ 256) twentySeventhLarge)
end PlotScale

theorem twentyEighthWins : twentySeventhEntry < twentyEighthEntry := by
  have h : 4 ≤ twentySeventhEntry := Nat.le_trans (by decide) twentySeventhLarge
  have s : twentySeventhEntry ≤ Front.gain twentySeventhEntry := Front.cutUp h twentySeventhEntry
  exact Nat.lt_trans (PlotScale.steps h (by omega : 0 < Front.gain twentySeventhEntry))
    PlotScale.twentyEighthJump


end
end TreeColors

/- ColorRatio.lean -/
/-! Positive fractions, tried in order. A step takes the first
fraction for which multiplication gives another whole number. -/
namespace TreeColors
noncomputable section
namespace Ratio
open Rewrite

abbrev Fraction := Nat × Nat
abbrev Program := List Fraction

def Eligible (x : Nat) (p : Fraction) := p.2 ∣ x*p.1

def next (x : Nat) : Program → Option Nat
  | [] => none
  | p::ps => if p.2 ∣ x*p.1 then some (x*p.1 / p.2) else next x ps

def Step (P : Program) (x y : Nat) := next x P = some y
def Halt (P : Program) (x k : Nat) :=
  ∃ y, Path (Step P) k x y ∧ next y P = none

def slots (n : Nat) := 4*n+6
def cap (n : Nat) := (slots n)^((slots n)^2)
def Small (n x : Nat) := 0 < x ∧ x ≤ cap n
def Budget (n x : Nat) (P : Program) :=
  Small n x ∧ P.length ≤ slots n ∧ ∀ q ∈ P, Small n q.1 ∧ Small n q.2
def Length (n k : Nat) := ∃ x P, Budget n x P ∧ Halt P x k
def run (n : Nat) := peak (Length n)

end Ratio

def twentyNinthEntry := Ratio.run twentyEighthEntry

namespace Ratio
open Rewrite

theorem unique {P x i j} (p : Halt P x i) (q : Halt P x j) : i = j := by
  obtain ⟨y,a,h⟩ := p
  induction a generalizing j with
  | stay =>
    obtain ⟨_,e,_⟩ := q
    cases e with
    | stay => rfl
    | via b =>
      unfold Step at b
      rw [h] at b
      cases b
  | via t _ ih =>
    obtain ⟨w,e,s⟩ := q
    cases e with
    | stay =>
      unfold Step at t
      rw [s] at t
      cases t
    | via b z =>
      have u := Option.some.inj (t.symm.trans b)
      subst_vars
      exact congrArg Nat.succ (ih ⟨w,z,s⟩ h)

theorem attained (n : Nat) : Peak (Length n) (run n) := by
  let l := List.range (cap n+1)
  let ps := words (Duet.pairs l) (slots n)
  let L := l.flatMap (fun x => ps.map (Prod.mk x))
  obtain ⟨v,e⟩ := Machine.boundOn L (fun p i => Halt p.2 p.1 i) (fun _ _ _ => unique)
  have good {x} (h : Small n x) : x ∈ l := List.mem_range.mpr (Nat.lt_succ_of_le h.2)
  apply hasPeak (b:=v)
  · rintro k ⟨x,P,⟨a,b,c⟩,s⟩
    have t : P ∈ ps := wordsMem b (fun p h => Duet.pair (good (c p h).1) (good (c p h).2))
    exact e _ (List.mem_flatMap.mpr ⟨_,good a,List.mem_map.mpr ⟨_,t,rfl⟩⟩) _ s
  have u : 0 < cap n := Nat.pow_pos (by unfold slots;omega : 0 < slots n)
  exact ⟨0,1,[],⟨⟨Nat.zero_lt_one,u⟩,Nat.zero_le _,fun _ m => by cases m⟩,1,.stay,rfl⟩

def Skip (x : Nat) (P : Program) := ∀ q ∈ P, ¬ Eligible x q

theorem skip {x P} (h : Skip x P) (Q) : next x (P++Q) = next x Q := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    unfold Eligible at a
    rw [List.cons_append,next,ite_eq_right a]
    exact ih b

theorem stop {x P} (h : Skip x P) : next x P = none := by
  simpa [next] using skip h []

theorem miss {x d} {p : Fraction} (g : 1 < d) (e : d ∣ p.2) (a : Nat.Coprime d x)
    (b : Nat.Coprime d p.1) : ¬ Eligible x p :=
  fun h => Nat.ne_of_gt g ((a.mul_right b).eq_one_of_dvd (Nat.dvd_trans e h))

theorem fires {x y} {p : Fraction} {P : Program}
    (m : p ∈ P) (pos : 0 < p.2) (e : x*p.1 = p.2*y)
    (h : ∀ q ∈ P, Eligible x q → q = p) (Q) : Step (P++Q) x y := by
  induction P with
  | nil => cases m
  | cons q P ih =>
    rw [Step,List.cons_append,next]
    split
    · rename_i g
      have t := h q List.mem_cons_self g
      subst q
      exact congrArg _ (Nat.div_eq_of_eq_mul_right pos e)
    rename_i g
    have w : p ≠ q := by
      rintro rfl
      exact g ⟨y,e⟩
    exact ih ((List.mem_cons.mp m).resolve_left w) (fun _ z => h _ (List.mem_cons_of_mem _ z))

theorem firesAt {x y : Nat} {n i : Nat} {p : Nat → Fraction}
    (l : i < n) (e : x*(p i).1 = (p i).2*y)
    (pos : 0 < (p i).2) (h : ∀ j, j < n → j ≠ i → ¬ Eligible x (p j))
    (Q) : Step ((List.range n).map p ++ Q) x y := by
  apply fires (p:=p i) (List.mem_map.mpr ⟨_,List.mem_range.mpr l,rfl⟩) pos e
  intro q t u
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp t
  have r : j = i := Classical.byContradiction (fun ne => h j (List.mem_range.mp m) ne u)
  rw [r]

theorem skipAll {n x : Nat} {p : Nat → Fraction}
    (h : ∀ j, j < n → ¬ Eligible x (p j)) : Skip x ((List.range n).map p) := by
  intro q t
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp t
  exact h j (List.mem_range.mp m)

end Ratio

end
end TreeColors

/- ColorFactors.lean -/
namespace TreeColors
noncomputable section
namespace Ratio

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fact k

theorem divides {i k} (p : 0 < i) (q : i ≤ k) : i ∣ fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fact]
    by_cases e : i = k+1
    · subst i;exact Nat.dvd_mul_right ..
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left ..)

theorem factPos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- Any difference of two indices divides the common multiplier. -/
def reg (n i : Nat) := fact (slots n)*(i+1)+1

theorem big (n i) : 1 < reg n i :=
  Nat.succ_lt_succ (Nat.mul_pos (factPos _) (Nat.succ_pos _))

theorem relativelyPrime {n i j} (a : i < j) (b : j < slots n) :
    Nat.Coprime (reg n i) (reg n j) := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.gcd_eq_one_iff.mpr
  intro c u v
  let m := fact (slots n)
  have d : c.Coprime m := by
    have t : Nat.Coprime (reg n i) m := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,reg,Nat.add_comm,Nat.mul_comm,
        Nat.gcd_add_mul_right_right,Nat.gcd_one_right]
    exact Nat.Coprime.coprime_dvd_left u t
  have e : reg n j = reg n i + m*(j-i) := by
    unfold m reg
    rw [Nat.add_right_comm,← Nat.mul_add,show i+1+(j-i) = j+1 by omega]
  rw [e] at v
  have l : c ∣ j-i := d.dvd_of_dvd_mul_left ((Nat.dvd_add_right u).mp v)
  exact d.eq_one_of_dvd (Nat.dvd_trans l (divides (by omega) (by omega)))

theorem apart {n i j} (a : i < slots n) (b : j < slots n) (e : i ≠ j) :
    Nat.Coprime (reg n i) (reg n j) := by
  rcases Nat.lt_or_gt_of_ne e with l|l
  · exact relativelyPrime l b
  exact (relativelyPrime l a).symm

def A (n) := reg n 0
def B (n) := reg n 1
def ticket (n i) := reg n (i+2)
def hot (n i) := reg n (n+3+i)
def aux (n i) := reg n (2*n+3+i)

def push (n i : Nat) : Fraction := (B n * ticket n i * aux n i,A n * hot n i)
def loop (n i : Nat) : Fraction := (hot n i,aux n i)
def quit (n i : Nat) : Fraction := (ticket n i,hot n i)
def back (n : Nat) : Fraction := (A n,B n)
def take (n : Nat) : Fraction := (A n,ticket n 0)
def wake (n i : Nat) : Fraction := (hot n i,ticket n (i+1))

def group (n : Nat) (f : Nat → Nat → Fraction) := (List.range n).map (f n)
def core (n : Nat) : Program := back n :: take n :: group n wake
def endPhase (n : Nat) : Program := group n quit ++ core n
def reset (n : Nat) : Program := group n loop ++ endPhase n
def engine (n : Nat) : Program := group n push ++ reset n

def input (n) := A n ^ n * ticket n n

end Ratio

end
end TreeColors

/- ColorFractionBound.lean -/
namespace TreeColors
noncomputable section
namespace Ratio

def limit (n) := (slots n)^(slots n+2)

theorem factLe {k m : Nat} (l : k ≤ m) : fact k ≤ m^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [fact,Nat.pow_succ'];exact Nat.mul_le_mul l (ih (by omega))

theorem bound {i n} (l : i < slots n) : reg n i ≤ limit n := by
  have p : 2 ≤ slots n := by unfold slots;omega
  have e : fact (slots n) * (i+1) ≤ slots n ^ (slots n+1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul (factLe (Nat.le_refl _)) l
  have q := Nat.pow_pos (by omega : 0 < slots n) (n:=slots n+1)
  have t := Nat.mul_le_mul_left (slots n ^ (slots n+1)) p
  unfold reg limit;rw [Nat.pow_succ];omega

theorem space {n k} (l : k ≤ n+3) : limit n ^ k ≤ cap n := by
  unfold limit cap
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by unfold slots;omega : 0 < slots n)
  have a := Nat.mul_le_mul_right k (show slots n + 2 ≤ 2 * slots n by unfold slots;omega)
  have b := Nat.mul_le_mul_left (slots n) (show 2*k ≤ slots n by unfold slots;omega)
  rw [Nat.mul_comm 2 (slots n),Nat.mul_assoc] at a
  rw [Nat.pow_two]
  exact Nat.le_trans a b

def Fits (n k x : Nat) := 0 < x ∧ x ≤ limit n ^ k

theorem Fits.mul {n i j x y} (p : Fits n i x) (q : Fits n j y) :
    Fits n (i+j) (x*y) :=
  ⟨Nat.mul_pos p.1 q.1,by rw [Nat.pow_add];exact Nat.mul_le_mul p.2 q.2⟩

theorem Fits.small {n i x} (p : Fits n i x) (l : i ≤ n+3) : Small n x :=
  ⟨p.1,Nat.le_trans p.2 (space l)⟩

theorem unit {n i} (l : i < slots n) : Fits n 1 (reg n i) :=
  ⟨Nat.lt_trans Nat.zero_lt_one (big n i),by rw [Nat.pow_one];exact bound l⟩

theorem budget (n) : Budget n (input n) (engine n) := by
  have a : Fits n 1 (A n) := unit (by unfold slots;omega)
  have b : Fits n 1 (B n) := unit (by unfold slots;omega)
  have t (i : Nat) (p : i ≤ n) : Fits n 1 (ticket n i) := unit (by unfold slots;omega)
  have h (i : Nat) (p : i < n) : Fits n 1 (hot n i) := unit (by unfold slots;omega)
  have w (i : Nat) (p : i < n) : Fits n 1 (aux n i) := unit (by unfold slots;omega)
  have init : Fits n n (A n ^ n) :=
    ⟨Nat.pow_pos a.1,Nat.pow_le_pow_left (by simpa using a.2) _⟩
  refine ⟨(init.mul (t n (Nat.le_refl _))).small (by omega),?_,?_⟩
  · simp [engine,reset,endPhase,core,group,slots]; omega
  intro q m
  simp only [engine,reset,endPhase,core,group,List.mem_append,List.mem_map,List.mem_range,
    List.mem_cons] at m
  rcases m with ⟨i,l,rfl⟩|⟨i,l,rfl⟩|⟨i,l,rfl⟩|rfl|rfl|⟨i,l,rfl⟩
  · exact ⟨((b.mul (t i (by omega))).mul (w i l)).small (by omega),
      (a.mul (h i l)).small (by omega)⟩
  · exact ⟨(h i l).small (by omega),(w i l).small (by omega)⟩
  · exact ⟨(t i (by omega)).small (by omega),(h i l).small (by omega)⟩
  · exact ⟨a.small (by omega),b.small (by omega)⟩
  · exact ⟨a.small (by omega),(t 0 (by omega)).small (by omega)⟩
  exact ⟨(h i l).small (by omega),(t (i+1) l).small (by omega)⟩

end Ratio

end
end TreeColors

/- ColorPriority.lean -/
/-! The first groups of fractions perform a transfer phase. The
remaining groups process powers of the ticket factors, lowest first. -/
namespace TreeColors
noncomputable section
namespace Ratio
open Rewrite

def Reserve (n k r : Nat) :=
  ∀ i, i < slots n → (∀ j, k ≤ j → j ≤ n → i ≠ j+2) → Nat.Coprime (reg n i) r

theorem Reserve.weaken {n k m r} (p : Reserve n k r) (l : m ≤ k) : Reserve n m r :=
  fun i t h => p i t (fun j a => h j (Nat.le_trans l a))

theorem Reserve.put {n k r i} (p : Reserve n k r) (a : k ≤ i) (b : i ≤ n) :
    Reserve n k (ticket n i*r) := by
  intro j l t
  exact (apart l (by unfold slots;omega : i+2 < slots n) (t i a b)).mul_right (p j l t)

theorem Reserve.repeat {n k r} (p : Reserve n k r) (b : k ≤ n) (a) :
    Reserve n k (ticket n k ^ a * r) := by
  induction a with
  | zero => simpa using p
  | succ a ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact ih.put (Nat.le_refl _) b

def Clear (n x : Nat) :=
  (∀ j, j < n → Nat.Coprime (hot n j) x) ∧
    ∀ j, j < n → Nat.Coprime (aux n j) x

def store (n a b r : Nat) := A n ^ a * B n ^ b * r

theorem cleared {n k r} (p : Reserve n k r) (a b : Nat) : Clear n (store n a b r) := by
  constructor <;> intro j t <;> unfold store <;>
    apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros; omega)) <;>
    apply Nat.Coprime.mul_right <;> apply Nat.Coprime.pow_right <;>
    apply apart <;> (try unfold slots) <;> omega

theorem noPush {n x i} (l : i < n) (z : (hot n i).Coprime x) :
    ¬ Eligible x (push n i) := by
  apply miss (d:=hot n i) (big ..) (Nat.dvd_mul_left ..) z
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.mul_right <;> apply apart <;> (try unfold slots) <;> omega
  apply apart <;> (try unfold slots) <;> omega

theorem noLoop {n x i} (l : i < n) (z : (aux n i).Coprime x) :
    ¬ Eligible x (loop n i) := by
  apply miss (d:=aux n i) (big ..) (Nat.dvd_refl _) z
  apply apart <;> (try unfold slots) <;> omega

theorem noQuit {n x i} (l : i < n) (z : (hot n i).Coprime x) :
    ¬ Eligible x (quit n i) := by
  apply miss (d:=hot n i) (big ..) (Nat.dvd_refl _) z
  apply apart <;> (try unfold slots) <;> omega

theorem idle {n x} (e : Clear n x) : next x (engine n) = next x (core n) := by
  rw [engine,reset,endPhase,skip (P:=group n push) (skipAll (fun _ l => noPush l (e.1 _ l))),
    skip (P:=group n loop) (skipAll (fun _ l => noLoop l (e.2 _ l))),
    skip (P:=group n quit) (skipAll (fun _ l => noQuit l (e.1 _ l)))]

theorem pos (n i) : 0 < reg n i := Nat.lt_trans Nat.zero_lt_one (big n i)

theorem pushStep {n i r} (l : i < n) (p : Reserve n i r) (a b) :
    Step (engine n) (hot n i * store n (a+1) b r)
      (aux n i * store n a (b+1) (ticket n i*r)) := by
  apply firesAt (p:=push n) l
  · simp only [push,store,Nat.pow_succ]
    ac_rfl
  · exact Nat.mul_pos (pos ..) (pos ..)
  intro j t d
  apply noPush t
  apply Nat.Coprime.mul_right _ ((cleared p (a+1) b).1 _ t)
  apply apart <;> (try unfold slots) <;> omega

theorem loopStep {n i x} (l : i < n) (p : Clear n x) :
    Step (engine n) (aux n i*x) (hot n i*x) := by
  have e : Skip (aux n i*x) (group n push) := by
    apply skipAll
    intro j t
    apply noPush t
    apply Nat.Coprime.mul_right _ (p.1 _ t)
    apply apart <;> (try unfold slots) <;> omega
  rw [Step,engine,skip e]
  apply firesAt (p:=loop n) l
  · simp only [loop]; ac_rfl
  · exact pos ..
  intro j t d
  apply noLoop t
  apply Nat.Coprime.mul_right _ (p.2 _ t)
  apply apart <;> (try unfold slots) <;> omega

theorem quitStep {n i r} (l : i < n) (p : Reserve n i r) (b) :
    Step (engine n) (hot n i * store n 0 b r) (store n 0 b (ticket n i*r)) := by
  let x := store n 0 b r
  have q := cleared p 0 b
  have a : Skip (hot n i*x) (group n push) := by
    apply skipAll
    intro j t
    apply miss (d:=A n) (big ..) (Nat.dvd_mul_right ..)
    · simp only [x,store,Nat.pow_zero,Nat.one_mul]
      apply Nat.Coprime.mul_right
      · apply apart <;> (try unfold slots) <;> omega
      apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros;omega))
      apply Nat.Coprime.pow_right
      apply apart <;> (try unfold slots) <;> omega
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.mul_right <;> apply apart <;> (try unfold slots) <;> omega
    apply apart <;> (try unfold slots) <;> omega
  have e : Skip (hot n i*x) (group n loop) := by
    apply skipAll
    intro j t
    apply noLoop t
    apply Nat.Coprime.mul_right _ (q.2 _ t)
    apply apart <;> (try unfold slots) <;> omega
  rw [Step,engine,reset,skip a,skip e]
  apply firesAt (p:=quit n) l
  · simp only [quit,x,store]; ac_rfl
  · exact pos ..
  intro j t d
  apply noQuit t
  apply Nat.Coprime.mul_right _ (q.1 _ t)
  apply apart <;> (try unfold slots) <;> omega

end Ratio

end
end TreeColors

/- ColorTickets.lean -/
namespace TreeColors
noncomputable section
namespace Ratio
open Rewrite

theorem applyFirst {x y} {p : Fraction} (l : 0 < p.2) (e : x*p.1=p.2*y)
    (P : Program) : next x (p::P) = some y := by
  rw [next,ite_eq_left (show p.2 ∣ x*p.1 from ⟨y,e⟩),Nat.div_eq_of_eq_mul_right l e]

theorem skipHead {x p} (s : ¬Eligible x p) (Q) : next x (p::Q) = next x Q := by
  unfold Eligible at s;rw [next,ite_eq_right s]

theorem backStep {n k r} (p : Reserve n k r) (a b) :
    Step (engine n) (store n a (b+1) r) (store n (a+1) b r) := by
  rw [Step,idle (cleared p _ _),core]
  apply applyFirst
  · exact pos ..
  simp only [store,back,Nat.pow_succ]
  ac_rfl

theorem unoccupied {n k r} (p : Reserve n k r) (a) :
    ¬ Eligible (store n a 0 r) (back n) := by
  apply miss (d:=B n) (big ..) (Nat.dvd_refl _)
  · simp only [store,Nat.pow_zero,Nat.mul_one]
    apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros;omega))
    apply Nat.Coprime.pow_right
    apply apart <;> (try unfold slots) <;> omega
  apply apart <;> (try unfold slots) <;> omega

theorem release {n r} (p : Reserve n 0 r) (a) :
    Step (engine n) (store n a 0 (ticket n 0*r)) (store n (a+1) 0 r) := by
  have s := p.put (Nat.le_refl _) (Nat.zero_le n)
  rw [Step,idle (cleared s _ _),core,skipHead (unoccupied s _)]
  apply applyFirst
  · exact pos ..
  simp only [store,take,Nat.pow_succ]
  ac_rfl

theorem noTake {n r k} (p : Reserve n k r) (l : 0 < k) (a) :
    ¬Eligible (store n a 0 r) (take n) := by
  apply miss (d:=ticket n 0) (big ..) (Nat.dvd_refl _)
  · simp only [store,Nat.pow_zero,Nat.mul_one]
    apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros;omega))
    apply Nat.Coprime.pow_right
    apply apart <;> (try unfold slots) <;> omega
  apply apart <;> (try unfold slots) <;> omega

theorem noWake {n r k} (p : Reserve n k r) (a) (j : Nat) (l : j < n) (t : j+1 < k) :
    ¬Eligible (store n a 0 r) (wake n j) := by
  apply miss (d:=ticket n (j+1)) (big ..) (Nat.dvd_refl _)
  · simp only [store,Nat.pow_zero,Nat.mul_one]
    apply Nat.Coprime.mul_right _ (p _ (by unfold slots;omega) (by intros;omega))
    apply Nat.Coprime.pow_right
    apply apart <;> (try unfold slots) <;> omega
  apply apart <;> (try unfold slots) <;> omega

theorem handles {n k r} (l : k < n) (p : Reserve n (k+1) r) (a) :
    Step (engine n) (store n a 0 (ticket n (k+1)*r)) (hot n k*store n a 0 r) := by
  have h := p.put (Nat.le_refl _) l
  rw [Step,idle (cleared h _ _),core,skipHead (unoccupied h _),
    skipHead (noTake h (Nat.succ_pos k) _)]
  have w : Skip (store n a 0 (ticket n (k+1)*r)) ((List.range k).map (wake n)) :=
    skipAll (fun j t => noWake h _ j (by omega) (by omega))
  have eq : List.range n = List.range k ++ [k] ++
      (List.range (n-(k+1))).map (fun j => k+1+j) := by
    rw [← List.range_succ,← List.range_add,Nat.add_sub_of_le l]
  rw [group,eq,List.map_append,List.map_append,List.append_assoc,skip w]
  apply applyFirst (p:=wake n k)
  · exact pos ..
  simp only [store,wake]
  ac_rfl

theorem terminal (n a) : next (store n a 0 1) (engine n) = none := by
  have h : Reserve n (n+1) 1 := fun _ _ _ => Nat.coprime_one_right _
  rw [idle (cleared h _ _),core,skipHead (unoccupied h _),skipHead (noTake h (Nat.succ_pos _) _)]
  exact stop (skipAll (fun j t => noWake h a j t (by omega)))

end Ratio

end
end TreeColors

/- ColorFractionTime.lean -/
namespace TreeColors
noncomputable section
namespace Ratio
open Rewrite Vectors

/-- The last two arguments count units held in stores, ignoring tickets. -/
def Goes (n x y a b : Nat) := ∃ j, Path (Step (engine n)) j x y ∧ b ≤ a+j

theorem Goes.thenDo {n x y z a b c} (p : Goes n x y a b) (q : Goes n y z b c) :
    Goes n x z a c := by
  obtain ⟨i,s,h⟩ := p
  obtain ⟨j,t,l⟩ := q
  exact ⟨i+j,chain s t,by omega⟩

theorem once {n x y a b} (p : Step (engine n) x y) (l : b ≤ a+1) : Goes n x y a b :=
  ⟨1,.via p .stay,l⟩

theorem drain {n i r} (l : i < n) (p : Reserve n i r) (a b) :
    Goes n (hot n i * store n a b r)
      (store n 0 (a+b) (ticket n i ^ (a+1) * r)) (a+b) (a+b) := by
  induction a generalizing b r with
  | zero =>
    rw [Nat.zero_add,Nat.pow_one]
    exact once (quitStep l p b) (by omega)
  | succ a ih =>
    have t := p.put (Nat.le_refl _) (by omega)
    have u := pushStep l p a b
    have v := loopStep l (cleared t a (b+1))
    rw [show a+1+b=a+(b+1) by omega,Nat.pow_succ (ticket n i) (a+1),Nat.mul_assoc]
    exact (once u (b:=a+(b+1)) (by omega)).thenDo
      ((once v (b:=a+(b+1)) (by omega)).thenDo (ih t _))

theorem refill {n i r} (p : Reserve n i r) (a b) :
    Goes n (store n a b r) (store n (a+b) 0 r) (a+b) (a+b) := by
  induction b generalizing a with
  | zero => exact ⟨0,.stay,Nat.le_refl _⟩
  | succ b ih =>
    rw [show a+(b+1) = a+1+b by omega]
    exact (once (backStep p a b) (by omega)).thenDo (ih _)

theorem resolve {n k r} (l : k ≤ n) (p : Reserve n k r) (a : Nat) :
    Goes n (store n a 0 (ticket n k*r)) (store n (finish k a) 0 r) a (finish k a) := by
  induction k generalizing r a with
  | zero => exact once (release p _) (Nat.le_refl _)
  | succ k ih =>
    have s := p.weaken (Nat.le_succ k)
    have loopMany (j b) : Goes n (store n b 0 (ticket n k ^ j * r))
        (store n (repeatOp (finish k) j b) 0 r) b (repeatOp (finish k) j b) := by
      induction j generalizing b with
      | zero =>
        rw [Nat.pow_zero,Nat.one_mul]
        exact ⟨0,.stay,Nat.le_refl _⟩
      | succ j t =>
        rw [Nat.pow_succ',Nat.mul_assoc,turn (finish k)]
        exact (ih (by omega) (s.repeat (by omega) j) _).thenDo (t _)
    have t := (once (handles l p a) (b:=a) (Nat.le_succ a)).thenDo (drain l s a 0)
    have d := refill (s.repeat (by omega) (a+1)) 0 a
    rw [Nat.zero_add] at d
    exact (t.thenDo d).thenDo (loopMany (a+1) a)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < run n := by
  have reserve : Reserve n n 1 := fun _ _ _ => Nat.coprime_one_right _
  obtain ⟨j,path,e⟩ := resolve (Nat.le_refl _) reserve n
  have u : store n n 0 (ticket n n*1) = input n := by simp [store,input]
  rw [u] at path
  have w := (attained n).2 j ⟨_,_,budget n,_,path,terminal _ _⟩
  have l := Reactor.payoff h
  omega

end Ratio

theorem twentyEighthLarge : 256 ≤ twentyEighthEntry :=
  Nat.le_trans twentySeventhLarge (Nat.le_of_lt twentyEighthWins)

namespace PlotScale
theorem twentyNinthJump : unit twentyEighthEntry < twentyNinthEntry :=
  Ratio.lower (Nat.le_trans (by decide : 4 ≤ 256) twentyEighthLarge)
end PlotScale

theorem twentyNinthWins : twentyEighthEntry < twentyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentyEighthLarge)) PlotScale.twentyNinthJump


end
end TreeColors

/- ColorCells.lean -/
/-! A one-dimensional synchronous cellular automaton. Each cell sees
only the old states at its two neighbours and itself. -/
namespace TreeColors
open Classical
noncomputable section
namespace Cells
open Rewrite

inductive Cell where
  | blank | base | fuel | sweep
  | idle (k : Nat)
  | head (k : Nat)
  deriving DecidableEq
open Cell

abbrev Triple := Cell × Cell × Cell
abbrev Rule := Triple → Cell
abbrev Tape := Int → Cell
def dead : Tape := fun _ => blank
def tick (R : Rule) (w : Tape) : Tape :=
  fun z => R (w (z-1),w z,w (z+1))
def Move (R : Rule) (u v : Tape) :=
  u ≠ dead ∧ tick R u = v

def alphabet (n : Nat) : List Cell :=
  [blank,base,fuel,sweep] ++
  ((List.range (2*n+1)).map idle ++ (List.range (2*n+1)).map head)
def sites (n : Nat) := (-1 : Int) :: (List.range (n+1)).map Int.ofNat

def Limited {A : Type} (X : List A) (L : List Cell) (f : A → Cell) :=
  ∀ i, (i ∈ X → f i ∈ L) ∧ (i ∉ X → f i = blank)
def Budget (n : Nat) (R : Rule) (w : Tape) :=
  R (blank,blank,blank) = blank ∧
  Limited (Vanish.triples (alphabet n)) (alphabet n) R ∧
  Limited (sites n) (alphabet n) w
def Life (n k : Nat) :=
  ∃ R w, Budget n R w ∧ Path (Move R) k w dead
def run (n : Nat) := peak (Life n)

end Cells

def thirtiethEntry := Cells.run twentyNinthEntry

namespace Cells
open Cell Rewrite

theorem unique {R x i j} (p : Path (Move R) i x dead)
    (q : Path (Move R) j x dead) : i = j := by
  have d : Deterministic (Move R) := fun s t => s.2.symm.trans t.2
  have t : Terminal (Move R) dead := fun _ e => e.1 rfl
  exact Nat.le_antisymm (noShortcut (R:=Move R) d t p (convert q)) (noShortcut (R:=Move R) d t q (convert p))

theorem tables {A : Type} (X : List A) (L : List Cell) :
    ∃ T : List (A → Cell), ∀ f, Limited X L f → f ∈ T := by
  induction X with
  | nil =>
    refine ⟨[fun _ => blank],fun f h => List.mem_singleton.mpr ?_⟩
    exact funext (fun i => (h i).2 (by simp))
  | cons a X ih =>
    obtain ⟨T,h⟩ := ih
    let put := fun (f : A → Cell) v i => if i = a then v else f i
    refine ⟨T.flatMap (fun f => L.map (put f)),fun f p => ?_⟩
    let g := fun i => if i ∈ X then f i else blank
    have l : Limited X L g := by
      intro i
      constructor
      · intro m;rw [show g i = f i from ite_eq_left m]
        exact (p i).1 (List.mem_cons_of_mem _ m)
      exact fun m => ite_eq_right m
    refine List.mem_flatMap.mpr ⟨g,h _ l,List.mem_map.mpr
      ⟨f a,(p a).1 List.mem_cons_self,?_⟩⟩
    funext i
    by_cases s : i = a
    · simp [put,s]
    by_cases t : i ∈ X
    · simp [put,g,t,s]
    exact (ite_eq_right s).trans ((ite_eq_right t).trans ((p i).2 (by simp [s,t])).symm)

theorem attained (n) : Peak (Life n) (run n) := by
  obtain ⟨Y,l⟩ := tables (Vanish.triples (alphabet n)) (alphabet n)
  obtain ⟨Z,r⟩ := tables (sites n) (alphabet n)
  let L := Y.flatMap (fun R => Z.map (Prod.mk R))
  obtain ⟨b,u⟩ := Machine.boundOn L (fun p k => Path (Move p.1) k p.2 dead)
    (fun _ _ _ => unique)
  apply hasPeak (b:=b)
  · rintro i ⟨R,w,⟨_,a,c⟩,e⟩
    exact u _ (List.mem_flatMap.mpr ⟨_,l R a,List.mem_map.mpr ⟨_,r w c,rfl⟩⟩) _ e
  have z {A} (v : List A) : Limited v (alphabet n) (fun _ => blank) :=
    fun _ => ⟨fun _ => by simp [alphabet],fun _ => rfl⟩
  exact ⟨0,fun _ => blank,dead,⟨rfl,z _,z _⟩,.stay⟩

end Cells

end
end TreeColors

/- ColorSignal.lean -/
namespace TreeColors
noncomputable section
namespace Cells
open Cell

def wake : Cell → Cell
  | base => sweep
  | idle k => head k
  | c => c

def front (l c r : Cell) : Cell :=
  match c with
  | head 0 => fuel
  | head (k+1) => if r = fuel then idle k else head k
  | sweep => blank
  | _ => match l with
    | head (k+1) => if c = fuel then head (k+1) else fuel
    | sweep => if c = fuel then sweep else c
    | _ => if r = head 0 then wake c else c

def rule (n : Nat) : Rule := fun t =>
  if t ∈ Vanish.triples (alphabet n) then front t.1 t.2.1 t.2.2 else blank

def Quiet (c : Cell) := c ≠ sweep ∧ ∀ k, c ≠ head k
def Good (n : Nat) (w : Tape) := ∀ i, w i ∈ alphabet n

theorem member {n c} : c ∈ alphabet n ↔ match c with
    | idle i | head i => i ≤ 2*n
    | _ => True := by
  cases c <;> simp [alphabet,Nat.lt_succ_iff]

theorem ok {n a b c} (p : a ∈ alphabet n) (q : b ∈ alphabet n) :
    front a b c ∈ alphabet n := by
  rw [member] at p q
  cases b <;> first | (rename_i k;cases k) | skip
  all_goals cases a <;> first | (rename_i k; cases k) | skip
  all_goals simp only [front] <;> (try split) <;> simp [wake,member] at * <;> omega

theorem ruleOK (n : Nat) :
    rule n (blank,blank,blank) = blank ∧
    Limited (Vanish.triples (alphabet n)) (alphabet n) (rule n) := by
  constructor
  · unfold rule;split <;> rfl
  intro u
  unfold rule
  constructor
  · intro t
    rw [ite_eq_left t]
    obtain ⟨a,x,g⟩ := List.mem_flatMap.mp t
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp g
    obtain ⟨b,y,h⟩ := List.mem_flatMap.mp m
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact ok x y
  exact fun m => ite_eq_right m

theorem localAt {n w} (h : Good n w) (i) :
    tick (rule n) w i = front (w (i-1)) (w i) (w (i+1)) :=
  ite_eq_left (Vanish.triple (h _) (h _) (h _))

theorem passive {a b c} (l : Quiet a) (s : Quiet b) :
    front a b c = if c = head 0 then wake b else b := by
  cases b <;> cases a <;> simp [Quiet,front] at *

end Cells

end
end TreeColors

/- ColorFrameStep.lean -/
namespace TreeColors
noncomputable section
namespace Cells
open Cell

abbrev Wing := Nat → Cell

def frame (p : Int) (l : Wing) (c : Cell) (r : Wing) : Tape := fun i =>
  if i < p then l (p-i-1).toNat else if i = p then c else r (i-p-1).toNat
def cons (c : Cell) (l : Wing) : Wing
  | 0 => c
  | i+1 => l i
def tail (l : Wing) : Wing := fun i => l (i+1)
def left (p : Int) (i : Nat) := p-1-(i : Int)
def right (p : Int) (i : Nat) := p+1+(i : Int)

theorem atLeft (p l c r i) : frame p l c r (left p i) = l i := by
  unfold frame left
  rw [ite_eq_left (by omega : p-1-(i : Int)<p),show (p-(p-1-i)-1).toNat=i by omega]

theorem atHead (p l c r) : frame p l c r p = c := by simp [frame]

theorem atRight (p l c r i) : frame p l c r (right p i) = r i := by
  unfold frame right
  rw [ite_eq_right (by omega : ¬ p+1+(i : Int)<p),
    ite_eq_right (by omega : p+1+(i : Int) ≠ p),show (p+1+i-p-1).toNat=i by omega]

theorem ext {x : Tape} {p l c r} (a : ∀ i, x (left p i) = l i)
    (b : x p = c) (d : ∀ i, x (right p i) = r i) : x = frame p l c r := by
  funext i
  unfold frame
  split
  · exact (congrArg x (show i = left p (p-i-1).toNat by unfold left; omega)).trans (a _)
  split
  · subst i; exact b
  exact (congrArg x (show i = right p (i-p-1).toNat by unfold right; omega)).trans (d _)

theorem shiftLeft (p l a c r) :
    frame p (cons a l) c r = frame (p-1) l a (cons c r) := by
  apply ext
  · intro i
    rw [show left (p-1) i = left p (i+1) by unfold left; omega,atLeft]; rfl
  · rw [show p-1 = left p 0 by unfold left;omega,atLeft]; rfl
  intro i
  cases i with
  | zero => rw [show right (p-1) 0 = p by unfold right;omega,atHead]; rfl
  | succ i => rw [show right (p-1) (i+1) = right p i by unfold right;omega,atRight]; rfl

theorem shiftRight (p l c a r) :
    frame p l c (cons a r) = frame (p+1) (cons c l) a r := by
  have h := shiftLeft (p+1) l c a r
  rw [show p+1-1=p by omega] at h
  exact h.symm

def Safe (n : Nat) (l : Wing) := ∀ i, l i ∈ alphabet n ∧ Quiet (l i)
theorem good {n l r c} (p) (a : Safe n l) (b : c ∈ alphabet n) (d : Safe n r) :
    Good n (frame p l c r) := by
  intro z;unfold frame
  split
  · exact (a _).1
  split
  · exact b
  exact (d _).1

theorem pulse {n l r c} (p) (a : Safe n l) (b : c ∈ alphabet n) (d : Safe n r) :
    tick (rule n) (frame p l c r) =
    frame p (cons (front (l 1) (l 0) c) (tail l))
      (front (l 0) c (r 0)) (cons (front c (r 0) (r 1)) (tail r)) := by
  have h := good p a b d
  apply ext
  · intro i
    rw [localAt h,atLeft,show left p i-1 = left p (i+1) by unfold left;omega,atLeft]
    cases i with
    | zero => rw [show left p 0+1=p by unfold left;omega,atHead];rfl
    | succ i =>
      rw [show left p (i+1)+1=left p i by unfold left;omega,atLeft,
        passive (a _).2 (a _).2,ite_eq_right ((a _).2.2 0)]
      rfl
  · rw [localAt h,atHead,show p-1=left p 0 by unfold left;omega,
      show p+1=right p 0 by unfold right;omega,atLeft,atRight]
  intro i
  rw [localAt h,atRight,show right p i+1 = right p (i+1) by unfold right;omega,atRight]
  cases i with
  | zero => rw [show right p 0-1=p by unfold right;omega,atHead];rfl
  | succ i =>
    rw [show right p (i+1)-1 = right p i by unfold right;omega,atRight,
      passive (d _).2 (d _).2,ite_eq_right ((d _).2.2 0)]
    rfl

end Cells

end
end TreeColors

/- ColorSweep.lean -/
namespace TreeColors
noncomputable section
namespace Cells
open Cell Rewrite

def space : Wing := fun _ => blank
def pending : List Nat → Wing
  | [] => cons base space
  | k::s => cons (idle k) (pending s)
def marks : Nat → Wing
  | 0 => space
  | b+1 => cons fuel (marks b)

def Within (n : Nat) (s : List Nat) := ∀ k ∈ s, k ≤ 2*n
def board (p : Int) (k : Nat) (s : List Nat) (b : Nat) :=
  frame p (pending s) (head k) (marks b)
def clean (p : Int) (b : Nat) := frame p space sweep (marks b)
def resume (p : Int) (s : List Nat) (b : Nat) := match s with
  | [] => clean p b
  | k::s => board p k s b

theorem safe0 (n) : Safe n space := fun _ => by simp [space,alphabet,Quiet]

theorem safeCons {n c l} (p : c ∈ alphabet n) (q : Quiet c) (h : Safe n l) :
    Safe n (cons c l) := by
  intro i
  cases i with
  | zero => exact ⟨p,q⟩
  | succ i => exact h i

theorem safeL {n s} (q : Within n s) : Safe n (pending s) := by
  induction s with
  | nil => exact safeCons (by simp [alphabet]) (by simp [Quiet]) (safe0 n)
  | cons k s ih =>
    obtain ⟨l,h⟩ := List.forall_mem_cons.mp q
    exact safeCons (member.mpr l) (by simp [Quiet]) (ih h)

theorem safeR (n b) : Safe n (marks b) := by
  induction b with
  | zero => exact safe0 n
  | succ b ih => exact safeCons (by simp [alphabet]) (by simp [Quiet]) ih

theorem extWing (l : Wing) : cons (l 0) (tail l) = l := by
  funext i;cases i <;> rfl

theorem active (p k s b) : board p k s b ≠ dead := by
  intro e
  have w := congrFun e p
  rw [board,atHead] at w
  cases w

theorem headFits {n k : Nat} (a : k ≤ 2*n) : head k ∈ alphabet n := member.mpr a

theorem zeroStep {n s} (h : Within n s) (p b) :
    Move (rule n) (board p 0 s b) (resume (p-1) s (b+1)) := by
  refine ⟨active _ _ _ _,?_⟩
  have l := safeL h
  have r := safeR n b
  rw [board,pulse p l (headFits (Nat.zero_le _)) r,
    passive (l _).2 (l _).2,ite_eq_left rfl]
  have z : front (head 0) (marks b 0) (marks b 1) = marks b 0 := by
    have m := (r 0).2
    have t := (r 1).2.2 0
    generalize marks b 0 = c at m ⊢
    cases c <;> simp [front,t,Quiet] at *
  rw [z,extWing,shiftLeft]
  cases s <;> rfl

theorem spawn {n s k} (u : k+1 ≤ 2*n) (h : Within n s) (p) :
    Move (rule n) (board p (k+1) s 0) (board p k s 1) := by
  refine ⟨active _ _ _ _,?_⟩
  have l := safeL h
  rw [board,pulse p l (headFits u) (safeR _ _),passive (l _).2 (l _).2,
    ite_eq_right (by simp : head (k+1) ≠ head 0),extWing]
  rfl

theorem split {n s k} (u : k+1 ≤ 2*n) (h : Within n s) (p b) :
    Move (rule n) (board p (k+1) s (b+1)) (board (p+1) (k+1) (k::s) b) := by
  refine ⟨active _ _ _ _,?_⟩
  have l := safeL h
  rw [board,pulse p l (headFits u) (safeR _ _),passive (l _).2 (l _).2,
    ite_eq_right (by simp : head (k+1) ≠ head 0),extWing,shiftRight]
  rfl

theorem live (p b) : clean p b ≠ dead := by
  intro e
  have w := congrFun e p
  rw [clean,atHead] at w
  cases w

theorem erase (n p b) : Path (Move (rule n)) (b+1) (clean p b) dead := by
  have u : cons blank space = space := by funext i;cases i <;> rfl
  induction b generalizing p with
  | zero =>
    refine .via (b:=dead) ⟨live _ _,?_⟩ .stay
    rw [clean,pulse p (safe0 n) (by simp [alphabet]) (safeR _ _)]
    have r : frame p space blank space = dead := by
      funext i; simp [frame,space,dead]
    change frame p (cons blank space) blank (cons blank space) = dead
    rwa [u]
  | succ b ih =>
    refine .via ⟨live _ _,?_⟩ (ih (p+1))
    rw [clean,pulse p (safe0 n) (by simp [alphabet]) (safeR _ _),shiftRight]
    change frame (p+1) (cons blank (cons blank space)) sweep (marks b) = _
    rw [u,u];rfl

end Cells

end
end TreeColors

/- ColorAck.lean -/
namespace TreeColors
noncomputable section
namespace Cells
open Cell Rewrite

def ack : Nat → Rate
  | 0 => fun b => b+1
  | k+1 => fun b => repeatOp (ack k) (b+1) 1

theorem returns {n k} (u : k ≤ 2*n) (b p) (s : List Nat) (h : Within n s) :
    ∃ j, Path (Move (rule n)) j (board p k s b) (resume (p-1) s (ack k b)) := by
  induction k generalizing b p s with
  | zero => exact ⟨1,.via (zeroStep h _ _) .stay⟩
  | succ k ih =>
    induction b generalizing p s with
    | zero =>
      obtain ⟨j,e⟩ := ih (by omega) 1 p s h
      exact ⟨j+1,.via (spawn u h _) e⟩
    | succ b v =>
      obtain ⟨j,e⟩ := v (p+1) (k::s) (List.forall_mem_cons.mpr ⟨by omega,h⟩)
      rw [show p+1-1 = p by omega] at e
      obtain ⟨m,w⟩ := ih (by omega) (ack (k+1) b) p s h
      exact ⟨j+m+1,.via (split u h p b) (chain e w)⟩

theorem noMore (b i : Nat) (h : b ≤ i) : marks b i = blank := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih =>
    cases i with
    | zero => omega
    | succ i => exact ih i (by omega)

def start (n) := board 0 (2*n) [] n

theorem budget (n) : Budget n (rule n) (start n) := by
  refine ⟨(ruleOK n).1,(ruleOK n).2,?_⟩
  have h : Within n [] := by simp [Within]
  intro z
  refine ⟨fun _ => good 0 (safeL h) (headFits (Nat.le_refl _)) (safeR n n) z,?_⟩
  intro m
  have a : z < -1 ∨ (n : Int) < z := by
    apply Classical.byContradiction
    intro e
    apply m
    by_cases b : z = -1
    · subst z; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨z.toNat,List.mem_range.mpr (by omega),by change (z.toNat : Int) = z;omega⟩)
  rcases a with p|p
  · rw [start,board,show z = left 0 ((-2-z).toNat+1) by unfold left;omega,atLeft]
    rfl
  rw [start,board,show z = right 0 (z-1).toNat by unfold right;omega,atRight]
  exact noMore _ _ (by omega)

theorem duration (n : Nat) : ack (2*n) n < run n := by
  obtain ⟨j,e⟩ := returns (Nat.le_refl (2*n)) n 0 [] (by simp [Within])
  have u := chain e (erase n (0-1) (ack (2*n) n))
  have h := (attained n).2 _ ⟨_,_,budget n,u⟩
  omega

theorem ackFacts (k : Nat) : Increases (ack k) ∧ ∀ x, x < ack k x := by
  induction k with
  | zero => exact ⟨fun _ _ l => Nat.succ_lt_succ l,fun _ => Nat.lt_succ_self _⟩
  | succ k ih =>
    refine ⟨increasesOfStep (fun _ => ih.2 _),fun x => ?_⟩
    have h := Vectors.iterGE ih.2 (x+1) 1
    exact Nat.lt_of_lt_of_le (by omega) h

theorem extra (k x) : x+2 ≤ ack (k+1) x := by
  have t := Vectors.iterGE (ackFacts k).2 (x+1) 1
  exact Nat.le_trans (by omega) t

theorem paid (k x : Nat) : repeatOp (ack k) (x+1) x ≤ ack (k+2) x := by
  let a := repeatOp (ack (k+1)) x 1
  have l (i) : 1+2*i ≤ repeatOp (ack (k+1)) i 1 := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [repeatOp]
      exact Nat.le_trans (by omega) (extra k _)
  have p : 1+2*x ≤ a := l x
  have b : x ≤ repeatOp (ack k) (a-x) 1 :=
    Nat.le_trans (by omega) (Vectors.iterGE (ackFacts k).2 _ _)
  change _ ≤ repeatOp (ack k) (a+1) 1
  rw [show a+1 = (a-x)+(x+1) by omega, repeatAdd _ (a-x) (x+1) 1]
  suffices ∀ i, repeatOp (ack k) i x ≤ repeatOp (ack k) i (repeatOp (ack k) (a-x) 1) from
    this (x+1)
  intro i
  induction i with
  | zero => exact b
  | succ i ih => exact Ramsey.weak (ackFacts k).1 ih

theorem fast (k x : Nat) : Vectors.finish k x ≤ ack (2*k) x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.mul_succ,Vectors.finish]
    apply Nat.le_trans _ (paid _ _)
    suffices ∀ i, repeatOp (Vectors.finish k) i x ≤ repeatOp (ack (2*k)) i x from
      this (x+1)
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i hp =>
      exact Nat.le_trans (ih _) (Ramsey.weak (ackFacts (2*k)).1 hp)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < run n :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right ..)
    (Nat.lt_of_lt_of_le (Reactor.payoff h) (fast n n))) (duration n)

end Cells

theorem twentyNinthLarge : 256 ≤ twentyNinthEntry :=
  Nat.le_trans twentyEighthLarge (Nat.le_of_lt twentyNinthWins)

namespace PlotScale
theorem thirtiethJump : unit twentyNinthEntry < thirtiethEntry :=
  Cells.lower (Nat.le_trans (by decide : 4 ≤ 256) twentyNinthLarge)
end PlotScale

theorem thirtiethWins : twentyNinthEntry < thirtiethEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentyNinthLarge)) PlotScale.thirtiethJump


end
end TreeColors

/- ColorMosaic.lean -/
/-! Finite oriented Wang tiles. The components of an edge colour are
just names. The only interior constraint is exact matching. -/
namespace TreeColors
noncomputable section
namespace Mosaic
open Cells Cell

abbrev Side := Cell × Cell × Bool
abbrev Rim := Cell × Bool
abbrev Tile := (Side × Side) × Rim × Rim
abbrev Rails := Int → Nat → Side
abbrev Boards := Int → Nat → Rim

def rim : Side := (blank,blank,false)
def edges {A : Type} (l : List A) :=
  l.flatMap fun a => [(a,false),(a,true)]
def stock (n : Nat) :=
  (Duet.pairs (edges (Duet.pairs (alphabet n)))).flatMap fun s =>
    (Duet.pairs (edges (alphabet n))).map fun t =>
      (((s.1.1.1,s.1.1.2,s.1.2),(s.2.1.1,s.2.1.2,s.2.2)),t)
def atSq (X : Rails) (Y : Boards) (i : Int) (j : Nat) : Tile :=
  ((X i j,X (i+1) j),Y i j,Y i (j+1))
structure Fits (n : Nat) (T : List Tile) (s : Tape) (w h : Nat)
    (l : Int) (X : Rails) (Y : Boards) : Prop where
  tall : 0 < h
  left : l ≤ -1
  right : (n : Int) < l+w
  ends : ∀ j, j < h → X l j = rim ∧ X (l+w) j = rim
  foot : ∀ i, l ≤ i → i < l+w → Y i 0 = (s i,true)
  roof : ∀ i, l ≤ i → i < l+w → (Y i h).1 = blank
  use : ∀ i j, l ≤ i → i < l+w → j < h → atSq X Y i j ∈ T

def Possible (n : Nat) (T : List Tile) (s : Tape) (w : Nat) :=
  ∃ h l X Y, Fits n T s w h l X Y
def First (n : Nat) (T : List Tile) (s : Tape) (w : Nat) :=
  T ∈ words (stock n) (stock n).length ∧ Cells.Limited (sites n) (alphabet n) s ∧
  Possible n T s w ∧ ∀ v, Possible n T s v → w ≤ v
def width (n : Nat) := peak (fun w => ∃ T s, First n T s w)

end Mosaic

def thirtyFirstEntry := Mosaic.width thirtiethEntry

namespace Mosaic
open Cells Cell

theorem attained {n} (e : ∃ T s w, First n T s w) :
    Peak (fun w => ∃ T s, First n T s w) (width n) := by
  obtain ⟨Z,r⟩ := tables (sites n) (alphabet n)
  let L := (words (stock n) (stock n).length).flatMap (fun T => Z.map (Prod.mk T))
  obtain ⟨b,u⟩ := Machine.boundOn L (fun p w => First n p.1 p.2 w)
    (fun _ _ _ a b => Nat.le_antisymm (a.2.2.2 _ b.2.2.1) (b.2.2.2 _ a.2.2.1))
  obtain ⟨T,s,w,h⟩ := e
  apply hasPeak (b:=b) _ ⟨w,T,s,h⟩
  rintro k ⟨D,t,m⟩
  exact u _ (List.mem_flatMap.mpr ⟨_,m.1,List.mem_map.mpr ⟨_,r t m.2.1,rfl⟩⟩) _ m

def bit (b : Bool) : Nat := if b then 1 else 0
def Accept (R : Rule) (p : Tile) : Prop :=
  let ((a,b,r),(c,d,t)) := p.1
  b = c ∧ b = p.2.1.1 ∧ R (a,b,d) = p.2.2.1 ∧
  bit r + bit p.2.1.2 = bit t + 2 * bit p.2.2.2

open Classical
def tiles (n : Nat) (R : Rule) := (stock n).filter (fun p => decide (Accept R p))

theorem legal (n : Nat) (R) : tiles n R ∈ words (stock n) (stock n).length :=
  wordsMem (List.length_filter_le _ _) (fun _ h => (List.mem_filter.mp h).1)

theorem forced {n R p} (h : p ∈ tiles n R) : Accept R p :=
  of_decide_eq_true (List.mem_filter.mp h).2

end Mosaic

end
end TreeColors

/- ColorPeriod.lean -/
namespace TreeColors
noncomputable section
namespace Mosaic
open Cells Cell

def mass (Y : Boards) (l : Int) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mass Y l j k + bit (Y (l+k) j).2

variable {n w h : Nat} {R : Rule} {s : Tape} {l : Int} {X : Rails} {Y : Boards}

theorem row (p : Fits n (tiles n R) s w h l X Y) (j : Nat) (a : j < h)
    (k : Nat) (u : k ≤ w) :
    mass Y l j k = bit (X (l+k) j).2.2 + 2 * mass Y l (j+1) k := by
  induction k with
  | zero => simp [mass,(p.ends _ a).1,rim,bit]
  | succ k ih =>
    have q : bit (X (l+k) j).2.2 + bit (Y (l+k) j).2 =
        bit (X (l+k+1) j).2.2 + 2 * bit (Y (l+k) (j+1)).2 :=
      (forced (p.use (l+k) j (by omega) (by omega) a)).2.2.2
    rw [mass,mass,show l+(↑(k+1 : Nat) : Int) = l+k+1 by omega]
    have := ih (by omega)
    omega

theorem period (p : Fits n (tiles n R) s w h l X Y) :
    w = 2^h * mass Y l h w := by
  have start (k : Nat) (u : k ≤ w) : mass Y l 0 k = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [mass,p.foot (l+k) (by omega) (by omega),ih (by omega)]
      rfl
  suffices ∀ j, j ≤ h → w = 2^j * mass Y l j w from this _ (Nat.le_refl _)
  intro j a
  induction j with
  | zero => simp [start _ (Nat.le_refl w)]
  | succ j ih =>
    have b := row p j a w (Nat.le_refl _)
    rw [(p.ends _ a).2,show bit rim.2.2 = 0 from rfl,Nat.zero_add] at b
    exact (ih (by omega)).trans (by rw [b,Nat.pow_succ,Nat.mul_assoc])

theorem wide (p : Fits n (tiles n R) s w h l X Y) : 2^h ≤ w := by
  have a := period p
  have q := p.right
  have v := p.left
  have b : 0 < mass Y l h w := by
    by_cases t : mass Y l h w = 0
    · rw [t,Nat.mul_zero] at a;omega
    omega
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ b) (Nat.le_of_eq a.symm)

def quotient (m : Nat) : Nat → Nat
  | 0 => m
  | j+1 => quotient m j / 2
def digit (m j : Nat) := decide (quotient m j % 2 = 1)
def carry (m j : Nat) := decide (quotient m j < quotient (m+1) j)

theorem column (m j : Nat) :
    bit (digit m j) + bit (carry m j) = bit (digit (m+1) j) + 2 * bit (carry m (j+1)) := by
  have close (t : Nat) :
      quotient m t ≤ quotient (m+1) t ∧ quotient (m+1) t ≤ quotient m t + 1 := by
    induction t with
    | zero => simp [quotient]
    | succ t ih => simp only [quotient];omega
  have := close j
  simp [bit,digit,carry,quotient]
  grind

theorem cycleEnd (b h j : Nat) (t : j < h) : digit (b*2^h) j = false := by
  have a : quotient (b*2^h) j = b*2^(h-j) := by
    induction j with
    | zero => rfl
    | succ i ih =>
      rw [quotient,ih (by omega),show h-i = (h-(i+1))+1 by omega,Nat.pow_succ,
          ← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  unfold digit
  rw [a,show h-j = (h-j-1)+1 by omega,Nat.pow_succ,← Nat.mul_assoc]
  simp

theorem firstDigit (j) : digit 0 j = false := by
  have a : quotient 0 j = 0 := by
    induction j with
    | zero => rfl
    | succ i ih => simp [quotient,ih]
  simp [digit,a]

end Mosaic

end
end TreeColors

/- ColorOverlap.lean -/
namespace TreeColors
noncomputable section
namespace Mosaic
open Cells Cell Rewrite

def readRow (Y : Boards) (l : Int) (w j : Nat) : Tape := fun i =>
  if l ≤ i ∧ i < l+w then (Y i j).1 else blank

variable {n w h : Nat} {R : Rule} {s : Tape} {l : Int} {X : Rails} {Y : Boards}

theorem overlaps (p : Fits n (tiles n R) s w h l X Y)
    {j} (a : j < h) {i : Int} (u : l ≤ i) (v : i ≤ l+w) :
    (X i j).1 = readRow Y l w j (i-1) ∧ (X i j).2.1 = readRow Y l w j i := by
  constructor
  · by_cases e : i = l
    · subst i
      rw [(p.ends j a).1,readRow,ite_eq_right (by omega)];rfl
    have t := forced (p.use (i-1) j (by omega) (by omega) a)
    have d : (X (i-1+1) j).1 = (Y (i-1) j).1 := t.1.symm.trans t.2.1
    rw [show i-1+1 = i by omega] at d
    exact d.trans (ite_eq_left (by omega)).symm
  by_cases e : i = l+w
  · subst i
    rw [(p.ends j a).2,readRow,ite_eq_right (by omega)];rfl
  have d : (X i j).2.1 = (Y i j).1 := (forced (p.use i j u (by omega) a)).2.1
  exact d.trans (ite_eq_left (by omega)).symm

theorem decoded (p : Fits n (tiles n R) s w h l X Y) (zero : R (blank,blank,blank) = blank)
    {j} (a : j < h) : tick R (readRow Y l w j) = readRow Y l w (j+1) := by
  funext i
  unfold tick
  by_cases box : l ≤ i ∧ i < l+w
  · have u := overlaps p a box.1 (Int.le_of_lt box.2)
    have v := overlaps p a (i:=i+1) (by omega) (by omega)
    rw [← u.1,← u.2,← v.2,readRow,ite_eq_left box]
    exact (forced (p.use _ _ box.1 box.2 a)).2.2.1
  have b (k : Int) (e : k ≤ l ∨ l+w ≤ k+1) : readRow Y l w j k = blank := by
    have z : l < l+w := Int.lt_of_le_of_lt p.left (by have := p.right;omega)
    by_cases q : l ≤ k ∧ k < l+w
    · rcases (show l = k ∨ k = l+w-1 by omega) with a₀|a₀
      · rw [← a₀,← (overlaps p a (i:=l) (by omega) (by omega)).2,(p.ends j a).1];rfl
      rw [a₀,← (overlaps p a (i:=l+w) (by omega) (by omega)).1,(p.ends j a).2];rfl
    exact ite_eq_right q
  rw [b (i-1) (by omega),b i (by omega),b (i+1) (by omega),zero]
  exact (ite_eq_right box).symm

theorem replay (p : Fits n (tiles n R) s w h l X Y) (b : Budget n R s) :
    repeatOp (tick R) h s = dead := by
  have start : s = readRow Y l w 0 := by
    funext i
    by_cases e : l ≤ i ∧ i < l+w
    · rw [readRow,ite_eq_left e,p.foot i e.1 e.2]
    rw [readRow,ite_eq_right e]
    apply (b.2.2 i).2
    intro q
    have a := p.left
    have t := p.right
    rcases List.mem_cons.mp q with rfl|m
    · omega
    obtain ⟨k,u,rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp u
    change ¬(l ≤ (k:Int) ∧ (k:Int) < l+w) at e
    omega
  have line (j) (a : j ≤ h) : repeatOp (tick R) j s = readRow Y l w j := by
    induction j with
    | zero => exact start
    | succ j ih => exact (congrArg (tick R) (ih (by omega))).trans (decoded p b.1 a)
  rw [line _ (Nat.le_refl _)]
  funext i
  unfold readRow
  split
  · exact p.roof i (by omega) (by omega)
  rfl

theorem follows {k t} (e : Path (Move R) k s t) : repeatOp (tick R) k s = t := by
  induction e with
  | stay => rfl
  | via a _ ih =>
    rw [show _ + 1 = 1 + _ from Nat.add_comm _ 1,repeatAdd]
    exact (congrArg (repeatOp (tick R) _) a.2).trans ih

theorem wait {k} (e : Path (Move R) k s dead)
    (a : repeatOp (tick R) h s = dead) : k ≤ h := by
  induction k generalizing s h with
  | zero => omega
  | succ k ih =>
    cases e with
    | via m q =>
      cases h with
      | zero => exact False.elim (m.1 a)
      | succ h =>
        rw [Nat.add_comm h 1,repeatAdd] at a
        exact Nat.succ_le_succ (ih q ((congrArg (repeatOp (tick R) h) m.2).symm.trans a))

end Mosaic

end
end TreeColors

/- ColorTiling.lean -/
namespace TreeColors
noncomputable section
namespace Mosaic
open Cells Cell Rewrite Classical

theorem color {A : Type} {a : A} {L} (h : a ∈ L) (b : Bool) :
    (a,b) ∈ edges L := by
  cases b <;> exact List.mem_flatMap.mpr ⟨_,h,by simp⟩

theorem enough {n R a b c d x y z t}
    (l : a ∈ alphabet n) (m : b ∈ alphabet n)
    (r : c ∈ alphabet n) (f : d ∈ alphabet n)
    (e : R (a,b,c) = d) (v : bit x + bit z = bit y + 2 * bit t) :
    (((a,b,x),(b,c,y)),(b,z),(d,t)) ∈ tiles n R := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨_,Duet.pair (color (Duet.pair l m) x)
    (color (Duet.pair m r) y),List.mem_map.mpr ⟨_,
      Duet.pair (color m z) (color f t),rfl⟩⟩,?_⟩
  exact decide_eq_true (show Accept R _ from ⟨rfl,rfl,e,v⟩)

variable {n : Nat} {R : Rule} {s : Tape}

theorem history (b : Budget n R s) (j : Nat) (i : Int) :
    repeatOp (tick R) j s i ∈ alphabet n ∧
    (i < -1 - j ∨ (n : Int)+j < i → repeatOp (tick R) j s i = blank) := by
  induction j generalizing i with
  | zero =>
    by_cases q : i ∈ sites n
    · refine ⟨(b.2.2 _).1 q,fun d => ?_⟩
      rcases List.mem_cons.mp q with rfl|m
      · omega
      obtain ⟨k,u,rfl⟩ := List.mem_map.mp m
      have := List.mem_range.mp u
      change (k:Int) < -1 - 0 ∨ (n : Int) + 0 < (k:Int) at d
      omega
    have z := (b.2.2 i).2 q
    exact ⟨by rw [repeatOp,z]; exact List.mem_cons_self,fun _ => z⟩
  | succ j ih =>
    have u := ih (i-1)
    have v := ih i
    have w := ih (i+1)
    exact ⟨(b.2.1 _).1 (Vanish.triple u.1 v.1 w.1),fun d => by
      rw [repeatOp,tick,u.2 (by omega),v.2 (by omega),w.2 (by omega),b.1]⟩

def posts (R : Rule) (s : Tape) (l : Int) : Rails := fun i j =>
  let v := repeatOp (tick R) j s
  (v (i-1),v i,digit (i-l).toNat j)
def runs (R : Rule) (s : Tape) (l : Int) : Boards := fun i j =>
  (repeatOp (tick R) j s i,carry (i-l).toNat j)

theorem existsGrid {k} (b : Budget n R s) (e : Path (Move R) k s dead) (a : 0 < k) :
    ∃ w, Possible n (tiles n R) s w := by
  let l : Int := -3-k
  let w := (n+2*k+7) * 2^k
  have t : n+2*k+7 ≤ w := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  refine ⟨w,k,l,posts R s l,runs R s l,a,by unfold l;omega,by unfold l;omega,
      fun j q => ?_,fun i _ _ => ?_,fun i _ _ => ?_,fun i j u _ _ => ?_⟩
  · have ll : l < -1-(j:Int) := by unfold l;omega
    have rr : (n:Int)+j < l+w-1 := by unfold l;omega
    unfold posts
    dsimp only
    rw [(history b j (l-1)).2 (by omega),(history b j l).2 (by omega),
      (history b j (l+w-1)).2 (by omega),(history b j (l+w)).2 (by omega),
      show (l-l).toNat = 0 by omega,firstDigit,show (l+w-l).toNat = w by omega,
      cycleEnd (n+2*k+7) k j q]
    exact ⟨rfl,rfl⟩
  · simp [runs,carry,quotient,repeatOp]
  · rw [runs,follows e];rfl
  · unfold atSq posts runs
    dsimp only
    rw [show i+1-1=i by omega,show (i+1-l).toNat = (i-l).toNat+1 by omega]
    exact enough (history b j (i-1)).1 (history b j i).1 (history b j (i+1)).1
      (history b (j+1) i).1 rfl (column _ _)

theorem lower (n : Nat) : 2^Cells.run n ≤ width n := by
  obtain ⟨R,s,b,e⟩ := (Cells.attained n).1
  obtain ⟨w,q,m⟩ := naturalsLeast (Possible n (tiles n R) s)
    (existsGrid b e (Nat.lt_of_le_of_lt (Nat.zero_le _) (duration n)))
  have f : First n (tiles n R) s w := ⟨legal n R,b.2.2,q,m⟩
  have upper := (attained ⟨_,_,_,f⟩).2 w ⟨_,_,f⟩
  obtain ⟨h,l,X,Y,g⟩ := q
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (wait e (replay g b)))
    (Nat.le_trans (wide g) upper)

end Mosaic

theorem thirtiethLarge : 256 ≤ thirtiethEntry :=
  Nat.le_trans twentyNinthLarge (Nat.le_of_lt thirtiethWins)

namespace PlotScale
theorem thirtyFirstJump : unit thirtiethEntry < thirtyFirstEntry := by
  have a := Cells.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtiethLarge)
  exact Nat.lt_of_lt_of_le (Nat.lt_trans a (Nat.lt_two_pow_self))
    (Mosaic.lower _)
end PlotScale

theorem thirtyFirstWins : thirtiethEntry < thirtyFirstEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtiethLarge)) PlotScale.thirtyFirstJump

end
end TreeColors

/- ColorStone.lean -/
/-! Word ultrafilters. The compactness argument uses the free
ultrafilter extension already proved for natural numbers. -/
namespace TreeColors
open Classical
noncomputable section
namespace Stone
open Maximal Alphabet

abbrev Test := Family Word
abbrev Point := Family Test

def andP (p q : Test) : Test := fun x => p x ∧ q x
def neg (p : Test) : Test := fun x => ¬p x
def allOf (l : List Test) : Test := fun x => ∀ p ∈ l, p x
def jointly (F : Point) := ∀ l : List Test, (∀ p ∈ l, F p) → ∃ x, allOf l x
structure Pure (U : Point) : Prop where
  some : ∀ {p}, U p → ∃ x, p x
  up : ∀ {p q}, U p → Sub p q → U q
  meet : ∀ {p q}, U p → U q → U (andP p q)
  either : ∀ p, U p ∨ U (neg p)

def code (w : Word) (k : Nat) := Alphabet.pair k (encode w)
def word (i : Nat) :=
  if h : ∃ w, ∃ k, code w k = i then choose h else []

theorem unpack (w : Word) (k : Nat) : word (code w k) = w := by
  have h : ∃ v, ∃ m, code v m = code w k := ⟨_,_,rfl⟩
  rw [word,dite_eq_left h]
  obtain ⟨_,e⟩ := choose_spec h
  exact inj (pairInj e).2

def accepts (F U : Point) := Pure U ∧ Sub F U

theorem extend {F : Point} (j : jointly F) : ∃ U, accepts F U := by
  let P := fun r : Blocks.SetN => ∃ p, F p ∧ r = p ∘ word
  have h : Blocks.Joint P := by
    intro l a n
    have cover : ∃ s : List Test, (∀ p ∈ s, F p) ∧ ∀ i, allOf s (word i) → Blocks.Hit l i := by
      induction l with
      | nil => exact ⟨[],by simp,by simp [Blocks.Hit]⟩
      | cons r l ih =>
        obtain ⟨p,u,rfl⟩ := a _ List.mem_cons_self
        obtain ⟨s,e,b⟩ := ih (fun _ t => a _ (List.mem_cons_of_mem _ t))
        refine ⟨p::s,List.forall_mem_cons.mpr ⟨u,e⟩,?_⟩
        intro i m q t
        rcases List.mem_cons.mp t with rfl|v
        · exact m _ List.mem_cons_self
        exact b i (fun _ t => m _ (List.mem_cons_of_mem _ t)) q v
    obtain ⟨s,a,b⟩ := cover
    obtain ⟨x,e⟩ := j s a
    exact ⟨code x n,by unfold code Alphabet.pair;omega,b _ (by rw [unpack];exact e)⟩
  obtain ⟨U,u,g⟩ := Blocks.extend h
  refine ⟨fun p => U (p ∘ word),⟨?_,?_,?_,?_⟩,fun p f => g ⟨p,f,rfl⟩⟩
  · intro p e
    obtain ⟨i,_,q⟩ := u.wide _ e 0
    exact ⟨word i,q⟩
  · exact fun {_ _} b t => u.up b (fun _ y => t y)
  · exact fun {_ _} b t => u.meet b t
  exact fun p => u.either (p ∘ word)

variable {U V W F : Point} {p q : Test}

theorem Pure.clean (u : Pure U) (a : U p) (b : U (neg p)) : False := by
  obtain ⟨_,v,w⟩ := u.some (u.meet a b)
  exact w v

theorem Pure.compl (u : Pure U) (b : ¬U p) : U (neg p) := (u.either p).resolve_left b

theorem Pure.all (u : Pure U) (b : ∀ x, p x) : U p := by
  apply Classical.byContradiction
  intro e
  obtain ⟨x,c⟩ := u.some (u.compl e)
  exact c (b x)

theorem Pure.inter (u : Pure U) {l} (e : ∀ p ∈ l, U p) : U (allOf l) := by
  induction l with
  | nil => exact u.all (by simp [allOf])
  | cons p l ih =>
    have b := ih (fun _ t => e _ (List.mem_cons_of_mem _ t))
    apply u.up (u.meet (e _ List.mem_cons_self) b)
    exact fun _ a => List.forall_mem_cons.mpr ⟨a.1,a.2⟩

theorem Pure.eq (u : Pure U) (v : Pure V) (e : Sub U V) : U = V := by
  apply antisym e
  exact fun p v' => Classical.byContradiction (fun b => v.clean v' (e (u.compl b)))

def prod (U V : Point) : Point := fun p => U (fun x => V (fun y => p (x++y)))

theorem Pure.prod (u : Pure U) (v : Pure V) : Pure (Stone.prod U V) := by
  constructor
  · intro p e
    obtain ⟨x,t⟩ := u.some e
    obtain ⟨y,h⟩ := v.some t
    exact ⟨_,h⟩
  · exact fun {_ _} a b => u.up a (fun _ t => v.up t (fun _ h => b h))
  · exact fun {_ _} a b => u.up (u.meet a b) (fun _ t => v.meet t.1 t.2)
  intro p
  rcases u.either (fun x => V (fun y => p (x++y))) with e|e
  · exact .inl e
  exact .inr (u.up e (fun _ t => v.compl t))

theorem assoc (U V W : Point) : prod (prod U V) W = prod U (prod V W) := by
  funext p
  unfold prod
  simp only [List.append_assoc]

def point (x : Word) : Point := fun p => p x
theorem atWord (x) : Pure (point x) :=
  ⟨fun {_} h => ⟨_,h⟩,fun {_ _} a e => e a,fun {_ _} a b => ⟨a,b⟩, fun p => em (p x)⟩

end Stone

end
end TreeColors

/- ColorIdealPoint.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Stone
open Maximal Alphabet

abbrev Region := Family Point
def must (S : Region) : Point := fun p => ∀ U, S U → U p
structure Compact (S : Region) : Prop where
  some : ∃ U, S U
  pure : ∀ {U}, S U → Pure U
  closed : ∀ {U}, accepts (must S) U → S U

def Restrict (S : Region) (F : Point) : Region := fun U => S U ∧ Sub F U
def Part (B S : Region) :=
  Compact S ∧ ∀ {U V}, S U ∨ B U → S V → S (prod U V)

variable {A B S : Region} {F U V W : Point}

theorem compactOf (e : ∃ U, accepts F U) : Compact (accepts F) :=
  ⟨e,fun {_} h => h.1,fun {_} h => ⟨h.1,fun _ b => h.2 (fun _ a => a.2 b)⟩⟩

theorem Compact.restrict (s : Compact S) (a : S U) (e : Sub F U) : Compact (Restrict S F) := by
  refine ⟨⟨U,a,e⟩,fun {_} h => s.pure h.1,fun {_} h => ?_⟩
  exact ⟨s.closed ⟨h.1,fun p t => h.2 (fun V v => t V v.1)⟩,
    fun p t => h.2 (fun _ v => v.2 t)⟩

theorem smallest (s : Part B S) : ∃ A, Part B A ∧ Sub A S ∧
    ∀ T, Part B T → Sub T A → Sub A T := by
  let set := fun (D : Region) (U : Point) => S U ∧ ¬D U
  let P := fun D => Part B (set D)
  have lim : ∀ C, Chain C → (∀ D, C D → P D) → P (union C) := by
    intro C c e
    have singleton : ∃ U, set (union C) U := by
      let F := fun p => must S p ∨ ∃ D, C D ∧ must (set D) p
      have j : jointly F := by
        intro l h
        have find : ∃ D, (C D ∨ D = (fun _ => False)) ∧ ∀ p ∈ l, must (set D) p := by
          induction l with
          | nil => exact ⟨_,.inr rfl,by simp⟩
          | cons p l ih =>
            obtain ⟨D,u,r⟩ := ih (fun _ b => h _ (List.mem_cons_of_mem _ b))
            rcases h _ List.mem_cons_self with y|⟨E,q,v⟩
            · exact ⟨D,u,List.forall_mem_cons.mpr ⟨fun _ a => y _ a.1,r⟩⟩
            have le : Sub D E ∨ Sub E D := by
              rcases u with a|rfl
              · exact c a q
              exact .inl (fun _ x => False.elim x)
            rcases le with m|m
            · exact ⟨E,.inl q,List.forall_mem_cons.mpr
                ⟨v,fun _ b _ a => r _ b _ ⟨a.1,fun k => a.2 (m k)⟩⟩⟩
            exact ⟨D,u,List.forall_mem_cons.mpr
              ⟨fun _ a => v _ ⟨a.1,fun k => a.2 (m k)⟩,r⟩⟩
        obtain ⟨D,hD,m⟩ := find
        have z : ∃ U, set D U := by
          rcases hD with a|rfl
          · exact (e D a).1.some
          obtain ⟨U,t⟩ := s.1.some
          exact ⟨_,t,id⟩
        obtain ⟨U,t⟩ := z
        have u := s.1.pure t.1
        exact u.some (u.inter (fun _ h => m _ h _ t))
      obtain ⟨U,u,g⟩ := extend j
      refine ⟨U,s.1.closed ⟨u,fun _ p => g (.inl p)⟩,?_⟩
      rintro ⟨D,b,t⟩
      exact ((e D b).1.closed (U:=U) ⟨u,fun p v => g (.inr ⟨D,b,v⟩)⟩).2 t
    refine ⟨⟨singleton,fun {_} a => s.1.pure a.1,?_⟩,?_⟩
    · intro U u
      refine ⟨s.1.closed ⟨u.1,fun _ p => u.2 (fun _ b => p _ b.1)⟩,?_⟩
      rintro ⟨D,b,v⟩
      exact ((e D b).1.closed (U:=U) ⟨u.1,fun _ p =>
        u.2 (fun _ a => p _ ⟨a.1,fun q => a.2 ⟨D,b,q⟩⟩)⟩).2 v
    intro U V a v
    refine ⟨s.2 (a.imp_left And.left) v.1,?_⟩
    rintro ⟨D,b,t⟩
    have cast {W} (h : set (union C) W) : set D W := ⟨h.1,fun q => h.2 ⟨D,b,q⟩⟩
    exact ((e D b).2 (a.imp_left cast) (cast v)).2 t
  obtain ⟨D,d,m⟩ := maximal P lim
  refine ⟨set D,d,fun _ t => t.1,?_⟩
  intro T t h U u
  let E := fun V => ¬ T V
  have eq : set E = T := funext (fun V => propext
    ⟨fun a => Classical.byContradiction a.2,fun a => ⟨(h a).1,fun f => f a⟩⟩)
  exact Classical.byContradiction (fun b => u.2 (m E (by unfold P;rw [eq];exact t)
    (fun _ q w => (h w).2 q) b))

end Stone

end
end TreeColors

/- ColorWordEllis.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Stone
open Maximal Alphabet

def translate (S : Region) (V : Point) : Region :=
  fun W => ∃ U, S U ∧ prod U V = W
def fiber (V W : Point) : Point :=
  fun p => ∃ q, W q ∧ p = fun x => V (fun y => q (x++y))

variable {U V W : Point} {A B S : Region}
theorem fiberEq (u : Pure U) (v : Pure V) (w : Pure W) :
    Sub (fiber V W) U ↔ prod U V = W := by
  constructor
  · exact fun e => (w.eq (u.prod v) (fun p t => e ⟨p,t,rfl⟩)).symm
  rintro e _ ⟨q,t,rfl⟩
  show prod U V q
  rwa [e]

theorem Compact.translate (s : Compact S) (v : Pure V) :
    Compact (Stone.translate S V) := by
  obtain ⟨A,a⟩ := s.some
  refine ⟨⟨_,A,a,rfl⟩,?_,?_⟩
  · rintro _ ⟨U,u,rfl⟩
    exact (s.pure u).prod v
  intro W w
  let F := fun p => must S p ∨ fiber V W p
  have j : jointly F := by
    intro l h
    have witness : ∃ q, W q ∧ ∀ U, S U → prod U V q → U (allOf l) := by
      induction l with
      | nil =>
        exact ⟨fun _ => True,w.1.all (fun _ => trivial),
          fun _ t _ => (s.pure t).all (by simp [allOf])⟩
      | cons p l ih =>
        obtain ⟨q,y,z⟩ := ih (fun _ t => h _ (List.mem_cons_of_mem _ t))
        have one : ∃ r, W r ∧ ∀ U, S U → prod U V r → U p := by
          rcases h p List.mem_cons_self with e|⟨r,u,rfl⟩
          · exact ⟨fun _ => True,w.1.all (fun _ => trivial),fun _ t _ => e _ t⟩
          exact ⟨r,u,fun _ _ d => d⟩
        obtain ⟨r,i,m⟩ := one
        refine ⟨andP r q,w.1.meet i y,?_⟩
        intro U u e
        have k := (s.pure u).prod v
        have x := m _ u (k.up e (fun _ c => c.1))
        have b := z _ u (k.up e (fun _ c => c.2))
        exact (s.pure u).up ((s.pure u).meet x b)
          (fun _ d => List.forall_mem_cons.mpr ⟨d.1,d.2⟩)
    obtain ⟨q,a,t⟩ := witness
    apply Classical.byContradiction
    intro e
    apply w.1.clean a
    apply w.2
    rintro _ ⟨U,b,rfl⟩
    exact ((s.pure b).prod v).compl (fun d => e ((s.pure b).some (t _ b d)))
  obtain ⟨U,u,g⟩ := extend j
  exact ⟨U,s.closed ⟨u,fun _ t => g (.inl t)⟩,
    (fiberEq u v w.1).mp (fun _ t => g (.inr t))⟩

theorem rightPart (s : Part B S) (v : S V) : Part B (translate S V) := by
  refine ⟨s.1.translate (s.1.pure v),?_⟩
  rintro U _ h ⟨W,w,rfl⟩
  have a : S U ∨ B U := by
    rcases h with ⟨X,x,rfl⟩|q
    · exact .inl (s.2 (.inl x) v)
    exact .inr q
  exact ⟨prod U W,s.2 a w,assoc ..⟩

theorem idempotent (s : Compact S)
    (m : ∀ {U V}, S U → S V → S (prod U V)) :
    ∃ U, S U ∧ prod U U = U := by
  let B : Region := fun _ => False
  have t : Part B S := ⟨s,fun {_ _} q => m (q.resolve_right id)⟩
  obtain ⟨A,a,r,b⟩ := smallest t
  obtain ⟨V,v⟩ := a.1.some
  obtain ⟨M,f,h⟩ := b _ (rightPart a v)
    (by rintro _ ⟨_,u,rfl⟩; exact a.2 (.inl u) v) v
  have z := a.1.pure v
  have y {U} (e : A U) := fiberEq (a.1.pure e) z z
  have g : Part B (Restrict A (fiber V V)) := by
    refine ⟨a.1.restrict f ((y f).mpr h),?_⟩
    intro U W e k
    have i := e.resolve_right id
    have o := a.2 (.inl i.1) k.1
    exact ⟨o,(y o).mpr (by rw [assoc,(y k.1).mp k.2,(y i.1).mp i.2])⟩
  exact ⟨V,r v,(y v).mp (b _ g (fun _ i => i.1) v).2⟩

end Stone

end
end TreeColors

/- ColorAbsorb.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Stone
open Maximal Alphabet

def support (p : Test) : Region := fun U => Pure U ∧ U p

theorem onSet {p : Test} {x} (t : p x) : Compact (support p) :=
  ⟨⟨point x,atWord x,t⟩,fun {_} h => h.1,fun {_} h => ⟨h.1,h.2 (fun _ a => a.2)⟩⟩

def fold (f : Word → Word) (U : Point) : Point := fun p => U (p ∘ f)

theorem imagePure {P} (p : Pure P) (f : Word → Word) : Pure (fold f P) := by
  refine ⟨?_,fun {_ _} a b => p.up a (fun _ e => b e),
    fun {_ _} a b => p.meet a b,fun a => p.either (a ∘ f)⟩
  intro q h
  obtain ⟨x,u⟩ := p.some h
  exact ⟨f x,u⟩

theorem imageMul (P Q : Point) (f : Rate) :
    fold (List.map f) (prod P Q) =
    prod (fold (List.map f) P) (fold (List.map f) Q) := by
  funext p
  simp only [fold,prod,Function.comp_def,List.map_append]

def put (a i x : Nat) := if x = a then i else x
def starts (a : Nat) : Test := fun w => Good (a+1) w ∧ ∃ l, w = a :: l

variable {a i : Nat} {P Q : Point}

theorem wordPart (a : Nat) : Part (support (Good a)) (support (Good a)) := by
  refine ⟨onSet (x:=[]) (by simp [Good]),?_⟩
  intro U V q t
  have u := q.elim id id
  exact ⟨u.1.prod t.1,u.1.up u.2 (fun _ b => t.1.up t.2 (fun _ e => join b e))⟩

theorem appendStart (p : support (starts a) P) (q : support (Good (a+1)) Q) :
    support (starts a) (prod P Q) := by
  refine ⟨p.1.prod q.1,p.1.up p.2 ?_⟩
  rintro _ ⟨h,l,rfl⟩
  exact q.1.up q.2 (fun y e => ⟨join h e,_,rfl⟩)

theorem variablePoint (p : support (Good a) P) (e : prod P P = P) :
    ∃ Q, support (starts a) Q ∧ prod Q P = Q ∧ prod Q Q = Q := by
  have letter : support (starts a) (point [a]) :=
    ⟨atWord _,fun _ t => by rw [List.mem_singleton.mp t]; omega,[],rfl⟩
  let S := translate (support (starts a)) P
  have c : Compact S := (onSet (p:=starts a) (x:=[a]) letter.2).translate p.1
  have y : ∀ {U}, S U → support (starts a) U ∧ prod U P = U := by
    rintro _ ⟨V,v,rfl⟩
    exact ⟨appendStart v ⟨p.1,p.1.up p.2 (fun _ g _ h => Nat.lt_succ_of_lt (g _ h))⟩,
      by rw [assoc,e]⟩
  have m : ∀ {U V}, S U → S V → S (prod U V) := by
    intro U V u v
    have w := (y v).1
    have t := appendStart (y u).1 ⟨w.1,w.1.up w.2 (fun _ h => h.1)⟩
    exact ⟨_,t,by rw [assoc,(y v).2]⟩
  obtain ⟨Q,q,t⟩ := idempotent c m
  exact ⟨Q,(y q).1,(y q).2,t⟩

theorem constant (p : support (Good a) P) (i) : fold (List.map (put a i)) P = P := by
  apply (imagePure p.1 _).eq p.1
  intro q e
  apply p.1.up (p.1.meet e p.2)
  intro w h
  have z : w.map (put a i) = w := by
    calc
      _ = w.map id := List.map_congr_left (fun _ m => ite_eq_right (Nat.ne_of_lt (h.2 _ m)))
      _ = w := List.map_id _
  exact (congrArg q z).mp h.1

theorem filled (p : support (starts a) P) (b : i < a) :
    support (Good a) (fold (List.map (put a i)) P) := by
  refine ⟨imagePure p.1 _,p.1.up p.2 ?_⟩
  intro w g x h
  obtain ⟨z,t,rfl⟩ := List.mem_map.mp h
  have l := g.1 z t
  unfold put
  split <;> omega

theorem absorb (a : Nat) :
    ∃ P Q, support (Good a) P ∧ support (starts a) Q ∧
      ∀ i, i < a → prod P (fold (List.map (put a i)) Q) = P ∧ prod (fold (List.map (put a i)) Q) P = fold (List.map (put a i)) Q := by
  obtain ⟨A,r,b,m⟩ := smallest (wordPart a)
  obtain ⟨P,p,e⟩ := idempotent r.1 (fun {_ _} x => r.2 (.inl x))
  obtain ⟨Q,q,d,f⟩ := variablePoint (b p) e
  refine ⟨P,Q,b p,q,?_⟩
  intro i h
  let V := fold (List.map (put a i)) Q
  have vp : prod V P = V := by
    have g := imageMul Q P (put a i)
    rw [d,constant (b p)] at g
    exact g.symm
  have v : A V := vp ▸ r.2 (.inr (filled q h)) p
  have vv : prod V V = V := (imageMul Q Q (put a i)).symm.trans (congrArg _ f)
  obtain ⟨W,_,t⟩ := m _ (rightPart r v)
    (by rintro _ ⟨_,u,rfl⟩;exact r.2 (.inl u) v) p
  refine ⟨?_,vp⟩
  change prod P V = P
  rw [← t,assoc,vv]

end Stone

end
end TreeColors

/- ColorBranch.lean -/
/-! A monochromatic Carlson-Simpson tree with one common left-variable
word per level. All finite choices of letters occur simultaneously. -/
namespace TreeColors
open Classical
noncomputable section
namespace Grove
open Stone Alphabet

def plug (a : Nat) (w : Word) (i : Nat) := w.map (put a i)
def level (a : Nat) (w : Word) (v : Nat → Word) (f : Rate) : Nat → Word
  | 0 => w
  | j+1 => level a w v f j ++ plug a (v j) (f j)

def Tree (a : Nat) (w : Word) (v : Nat → Word) :=
  Good a w ∧ ∀ i, starts a (v i)

def Flat {X : Type} (C : Word → X) (a : Nat) (w : Word) (v : Nat → Word) (c : X) :=
  ∀ j (f : Rate), (∀ i, i < j → f i < a) → C (level a w v f j) = c

theorem meetAll {P : Point} (p : Pure P) {a} (r : Nat → Test)
    (h : ∀ i, i < a → P (r i)) : P (fun w => ∀ i, i < a → r i w) := by
  induction a with
  | zero => exact p.all (by simp)
  | succ a ih =>
    have g := ih (fun i s => h i (by omega))
    apply p.up (p.meet g (h a (by omega)))
    intro w e i s
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ s) with rfl|m
    · exact e.2
    exact e.1 i m

theorem dye {X : Type} {P : Point} (p : Pure P) (C : Word → X) (L : List X)
    (h : ∀ w, C w ∈ L) : ∃ c, P (fun w => C w = c) := by
  suffices ∀ l : List X, P (fun w => C w ∈ l) → ∃ c, P (fun w => C w = c) from
    this L (p.all h)
  intro l
  induction l with
  | nil =>
    intro e
    obtain ⟨_,t⟩ := p.some e
    cases t
  | cons c l ih =>
    intro e
    rcases p.either (fun w => C w = c) with t|t
    · exact ⟨c,t⟩
    exact ih (p.up (p.meet e t) (fun _ u => (List.mem_cons.mp u.1).resolve_left u.2))

def face (a : Nat) (Q : Point) (i : Nat) := fold (List.map (put a i)) Q
def coherent (a : Nat) (P Q : Point) :=
  ∀ i, i < a → prod P (face a Q i) = P ∧ prod (face a Q i) P = face a Q i

def next (a : Nat) (q : Test) (v : Word) : Test :=
  fun z => ∀ i, i < a → q (plug a v i ++ z)
def Ready (a : Nat) (Q : Point) (q : Test) :=
  q [] ∧ ∀ i, i < a → face a Q i q

variable {a : Nat} {P Q : Point}

theorem beginTree (p : support (Good a) P) (e : coherent a P Q) (q : Test) (h : P q) :
    ∃ w, Good a w ∧ Ready a Q (fun z => q (w++z)) := by
  have y (i) (d : i < a) : prod P (face a Q i) q := by rw [(e i d).1];exact h
  obtain ⟨w,g,k,r⟩ := p.1.some (p.1.meet p.2 (p.1.meet h
    (meetAll p.1 (fun i w => face a Q i (fun z => q (w++z))) y)))
  exact ⟨w,g,by simpa using k,r⟩

theorem branch (s : support (starts a) Q) (e : coherent a P Q)
    (q : Test) (b : Ready a Q q) :
    ∃ v, starts a v ∧ Ready a Q (next a q v) := by
  have stay (i j) (x : i < a) (y : j < a) :
      prod (face a Q i) (face a Q j) q := by
    have g : prod (face a Q i) (face a Q j) =
        prod (prod (face a Q i) P) (face a Q j) := by rw [(e i x).2]
    rw [g,assoc,(e j y).1,(e i x).2]
    exact b.2 i x
  let R := fun i v => q (plug a v i) ∧
    ∀ j, j < a → face a Q j (fun z => q (plug a v i ++ z))
  have r (i) (x : i < a) : Q (R i) :=
    s.1.meet (b.2 i x) (meetAll s.1 (fun j v =>
      face a Q j (fun z => q (plug a v i ++ z))) (fun j y => stay i j x y))
  obtain ⟨v,h,t⟩ := s.1.some (s.1.meet s.2 (meetAll s.1 R r))
  refine ⟨v,h,fun i x => ?_,?_⟩
  · simpa using (t i x).1
  intro j y
  exact meetAll (imagePure s.1 (List.map (put a j))) (fun i z =>
    q (plug a v i ++ z)) (fun i x => (t i x).2 _ y)

theorem infinite (a : Nat) {X : Type} (C : Word → X) (L : List X)
    (h : ∀ w, C w ∈ L) : ∃ w v, Tree a w v ∧ ∃ c, Flat C a w v c := by
  obtain ⟨P,Q,p,s,e⟩ := absorb a
  obtain ⟨c,u⟩ := dye p.1 C L h
  obtain ⟨w,g,b⟩ := beginTree p e _ u
  let State := Subtype (Ready a Q)
  let init : State := ⟨fun z => C (w++z) = c,b⟩
  let ask := fun x : State => branch s e x.val x.property
  let take := fun x : State => choose (ask x)
  let run : Nat → State := Nat.rec init (fun _ x =>
    ⟨next a x.val (take x),(choose_spec (ask x)).2⟩)
  let v := fun j => take (run j)
  refine ⟨w,v,⟨g,fun i => (choose_spec (ask (run i))).1⟩,c,?_⟩
  intro j f m
  have loop (k) (t : k ≤ j) : ∀ z, (run k).val z → C (level a w v f k ++ z) = c := by
    induction k with
    | zero => exact fun _ r => r
    | succ k ih =>
      intro z r
      have y : next a (run k).val (v k) z := r
      rw [level,List.append_assoc]
      exact ih (by omega) _ (y (f k) (m k t))
  simpa using loop j (Nat.le_refl _) [] (run j).property.1

theorem leftPad (a : Nat) (u w : Word) (v f) (j) :
    level a (u++w) v f j = u ++ level a w v f j := by
  induction j with
  | zero => rfl
  | succ i ih => rw [level,level,ih,List.append_assoc]

def depth (w : Word) (v : Nat → Word) : Rate := fun i =>
  (level 0 w v (fun _ => 0) i).length

theorem size (w v j) : depth w v (j+1) = depth w v j + (v j).length := by
  simp [depth,level,plug]

theorem lengths (a w v f j) : (level a w v f j).length = depth w v j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [level,List.length_append,ih,size]; exact congrArg _ (List.length_map _)

theorem Tree.inc {w v} (s : Tree a w v) : Increases (depth w v) := by
  apply increasesOfStep
  intro j
  obtain ⟨z,e⟩ := (s.2 j).2
  rw [size,e,List.length_cons]
  omega

theorem sound {w v} (s : Tree a w v) (j) {f : Rate} (h : ∀ i, i < j → f i < a) :
    Good a (level a w v f j) := by
  induction j with
  | zero => exact s.1
  | succ j ih =>
    rw [level]
    apply join (ih (fun i e => h i (by omega)))
    intro i m
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
    have d := (s.2 j).1 x r
    have t := h j (Nat.lt_succ_self _)
    unfold put
    split <;> omega

end Grove

end
end TreeColors

/- ColorGrove.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Grove
open Alphabet Ramsey

def Found (n N : Nat) (C : Paint) :=
  ∃ w v, Tree n w v ∧ n ≤ w.length ∧
    depth w v (Front.length n (depth w v)) < N ∧
    ∃ c, ∀ j, j ≤ Front.length n (depth w v) → ∀ f : Rate,
      (∀ i, i < j → f i < n) → C (level n w v f j) = c
def Counter (n N : Nat) := ∃ C, (∀ w, C w < n) ∧ ¬Found n N C
def run (n : Nat) := peak (Counter n)

end Grove

def thirtySecondEntry := Grove.run thirtyFirstEntry

namespace Grove
open Alphabet Ramsey

def display (X : Nat → Paint) : Paint := fun w => X w.length w
def Prefix (n N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < n) ∧ X i = clip (menu n i) C) ∧
    ¬Found n N (display X)

theorem menus (n) : Menus (Prefix n) := by
  constructor
  · intro k m x y le e p
    constructor
    · intro i h
      rw [← e _ h]
      exact p.1 i (by omega)
    rintro ⟨w,v,k',u,s,c,t⟩
    apply p.2
    refine ⟨w,v,k',u,Nat.lt_of_lt_of_le s le,c,?_⟩
    intro j z f g
    have l := Nat.lt_of_le_of_lt (weak k'.inc z) s
    unfold display
    rw [e _ ((lengths _ _ _ f j).symm ▸ l : (level n w v f j).length < k)]
    exact t _ z _ g
  intro i
  obtain ⟨L,t⟩ := tables (menu n i) n
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,b,e⟩ := p.1 i l
  rw [e];exact t C b

theorem exactRun {n} (h : 0 < n) : Peak (Counter n) (run n) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Prefix n m X := by
      obtain ⟨m,a,C,b,t⟩ := u j
      refine ⟨m,a,fun i => clip (menu n i) C,fun _ _ => ⟨C,b,rfl⟩,?_⟩
      rintro ⟨w,v,k,g,e,c,y⟩
      apply t
      refine ⟨w,v,k,g,e,c,?_⟩
      intro r l f d
      have p := y r l f d
      simp only [display,clip] at p
      rwa [ite_eq_left (has (sound k r d) (Nat.le_refl _))] at p
    obtain ⟨X,H⟩ := compactPlay (menus n) many
    have b (w) : display X w < n := by
      obtain ⟨C,t,e⟩ := (H (w.length+1)).1 w.length (Nat.lt_succ_self _)
      unfold display
      rw [e]
      unfold clip;split
      · exact t _
      exact h
    let s := List.replicate n 0
    obtain ⟨w,v,k,c,t⟩ := infinite n (fun w => display X (s++w))
      (List.range n) (fun _ => List.mem_range.mpr (b _))
    let f := depth (s++w) v
    apply (H (f (Front.length n f)+1)).2
    refine ⟨s++w,v,⟨join (zeros h _) k.1,k.2⟩,by simp [s],Nat.lt_succ_self _,c,?_⟩
    intro j _ z g
    rw [leftPad]
    exact t _ z g
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => h,fun ⟨_,_,_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

open Front PlotScale

theorem endpoint {n f} (h : 4 ≤ n) (l : Increases f) (s : n ≤ f 0)
    (p : tint n (f 0) = tint n (f (Front.pivot n f))) :
    speed (speed (gain n)) ≤ f (Front.length n f) := by
  have v : 4 ≤ gain n := Nat.le_trans h (cutUp h n)
  have b := high h l s p
  apply Nat.le_trans _ (order l _)
  unfold Front.length
  rw [many,chain,many,chain]
  have z := second l (Nat.le_refl _) _ _ v b
  exact (second l (Nat.le_refl _) _ _ (Nat.le_trans v (Nat.le_of_lt z.1)) z.2).2

theorem long {n} (h : 4 ≤ n) : speed (speed (gain n)) ≤ run n := by
  apply (exactRun (by omega : 0 < n)).2
  refine ⟨fun w => tint n w.length,fun _ => (chosen h _).1.1,?_⟩
  rintro ⟨w,v,k,b,t,c,u⟩
  let f := depth w v
  have a : ∀ j, j ≤ Front.length n f → tint n (f j) = c := by
    intro j m
    have e : tint n (level n w v (fun _ => 0) j).length = c :=
      u j m (fun _ => 0) (by intros;omega)
    rwa [lengths] at e
  have j : Front.pivot n f ≤ Front.length n f := by
    unfold Front.length Front.pivot
    rw [many,chain,many,chain]
    exact Nat.le_trans (Front.later ..) (Front.later ..)
  exact Nat.not_lt_of_le (endpoint h k.inc b
    ((a 0 (Nat.zero_le _)).trans (a _ j).symm)) t

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (gain n) n < run n := by
  have t : n ≤ gain n := cutUp h n
  have v : 4 ≤ gain n := by omega
  have a : repeatOp unit (gain n) n ≤ speed (gain n) :=
    Nat.le_trans (iterMono h t _)
      (Stair.higher (r:=1) v (by omega : 1 ≤ gain n))
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt a
    (Stair.grows _ _ (Nat.le_trans v (Nat.le_of_lt (Stair.grows _ _ v))))) (long h)

end Grove

theorem thirtyFirstLarge : 256 ≤ thirtyFirstEntry :=
  Nat.le_trans thirtiethLarge (Nat.le_of_lt thirtyFirstWins)

namespace PlotScale
theorem thirtySecondJump : repeatOp unit (Front.gain thirtyFirstEntry) thirtyFirstEntry < thirtySecondEntry :=
  Grove.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtyFirstLarge)
end PlotScale

theorem thirtySecondWins : thirtyFirstEntry < thirtySecondEntry := by
  have h : 4 ≤ thirtyFirstEntry := Nat.le_trans (by decide) thirtyFirstLarge
  have s : thirtyFirstEntry ≤ Front.gain thirtyFirstEntry := Front.cutUp h thirtyFirstEntry
  exact Nat.lt_trans (PlotScale.steps h (by omega : 0 < Front.gain thirtyFirstEntry))
    PlotScale.thirtySecondJump

end
end TreeColors

/- ColorRigid.lean -/
/-! A partition of the natural numbers with infinitely many blocks,
numbered in order of first occurrence. -/
namespace TreeColors
open Classical
noncomputable section
namespace Dual
open Alphabet Ramsey

structure Partition where
  name : Rate
  cut : Rate
  hit : ∀ i, name (cut i) = i
  before : ∀ i j, i < cut j → name i < j

namespace Partition
variable {p q : Partition}

theorem inc (p : Partition) : Increases p.cut := by
  intro i j h
  apply Nat.lt_of_not_ge
  intro r
  rcases Nat.eq_or_lt_of_le r with e|e
  · exact Nat.ne_of_lt h (by rw [← p.hit i,← e,p.hit])
  have g := p.before (p.cut j) i e
  rw [p.hit] at g
  omega

theorem first (p : Partition) : p.cut 0 = 0 :=
  Nat.eq_zero_of_not_pos (fun h => Nat.not_lt_zero _ (p.before 0 0 h))

theorem slow (p : Partition) (i) : i ≤ p.cut i := by
  have := Front.order p.inc i
  omega

theorem early (p : Partition) (i) : p.name i ≤ i :=
  Nat.le_of_lt_succ (p.before i (i+1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (p.slow _)))

def trivial : Partition := ⟨id,id,fun _ => rfl,fun _ _ h => h⟩
def comp (q p : Partition) : Partition where
  name := q.name ∘ p.name
  cut := p.cut ∘ q.cut
  hit := fun i => by simp [p.hit,q.hit]
  before := fun i j h => q.before _ _ (p.before _ _ h)

theorem assoc (r q p : Partition) : (r.comp q).comp p = r.comp (q.comp p) := rfl

def pre (p : Partition) (k : Nat) : Word := chunk (p.cut k) p.name

theorem len (p : Partition) (k) : (p.pre k).length = p.cut k := lengthChunk ..

theorem atPre (p : Partition) {i k} (e : i < p.cut k) :
    (p.pre k).getD i 0 = p.name i := KeySet.atIndex _ e

theorem colors (p : Partition) (k) : Good k (p.pre k) := by
  intro i h
  obtain ⟨j,b,rfl⟩ := Alphabet.indexChunk h
  exact p.before j k b

theorem cutEq {k} (e : p.pre k = q.pre k) : p.cut k = q.cut k := by
  rw [← p.len,e,q.len]

theorem agree {k} (e : p.pre k = q.pre k) :
    Agree (p.cut k) p.name q.name := by
  intro i b
  rw [← p.atPre b,e,q.atPre ((cutEq e) ▸ b)]

def expand (p : Partition) (w : Word) : Word :=
  (p.pre w.length).map (fun i => w.getD i 0)

theorem merge (p q : Partition) (k : Nat) :
    p.expand (q.pre k) = (q.comp p).pre k := by
  rw [expand,q.len]
  change (chunk (p.cut (q.cut k)) p.name).map _ = chunk _ _
  rw [mapChunk]
  apply KeySet.sameChunk
  intro i h
  exact q.atPre (p.before _ _ h)

def Fixed (p : Partition) (d : Nat) := ∀ i, i < d → p.cut i = i

theorem fixedName {d} (e : p.Fixed d) (i) (h : i < d) : p.name i = i := by
  have s := p.hit i
  rwa [e _ h] at s

theorem keep {d k} (e : p.Fixed d) (a : q.cut k < d) :
    (q.comp p).pre k = q.pre k := by
  change chunk (p.cut (q.cut k)) (q.name ∘ p.name) = chunk _ _
  rw [e _ a]
  apply KeySet.sameChunk
  exact fun i h => congrArg q.name (fixedName e i (by omega))

end Partition

end Dual

end
end TreeColors

/- ColorLoom.lean -/
namespace TreeColors
noncomputable section
namespace Dual
open Alphabet Ramsey

def Threads (w : Nat → Word) :=
  (∀ j, Good j (w j)) ∧ ∀ j, ∃ u, w (j+1) = w j ++ j :: u

theorem realize {w} (t : Threads w) : ∃ p : Partition, ∀ j, p.pre j = w j := by
  let r := fun j => (w j).length
  have inc : Increases r := by
    apply increasesOfStep
    intro j
    obtain ⟨u,e⟩ := t.2 j
    simp [r,e]
  have keep (i j k) (m : i < r j) (b : j ≤ k) :
      (w k).getD i 0 = (w j).getD i 0 := by
    induction b with
    | refl => rfl
    | @step l h ih =>
      obtain ⟨u,e⟩ := t.2 l
      have q : i < (w l).length := Nat.lt_of_lt_of_le m (weak inc h)
      rw [e,List.getD_eq_getElem?_getD,List.getElem?_append_left q,
        ← List.getD_eq_getElem?_getD,ih]
  let f := fun i => (w (i+1)).getD i 0
  have law (j i) (b : i < r j) : f i = (w j).getD i 0 := by
    have a := Front.order inc (i+1)
    have y : i < r (i+1) := by omega
    exact (keep i (i+1) (j+i+1) y (by omega)).symm.trans (keep i j _ b (by omega))
  have hit (j) : f (r j) = j := by
    obtain ⟨u,e⟩ := t.2 j
    rw [law (j+1) _ (inc (Nat.lt_succ_self _)),e,List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have before (i j) (b : i < r j) : f i < j := by
    have l : i < (w j).length := b
    rw [law _ _ b,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem l]
    exact t.1 _ _ (List.getElem_mem ..)
  refine ⟨⟨f,r,hit,before⟩,?_⟩
  intro j
  change chunk (r j) f = w j
  apply List.ext_getElem (lengthChunk _ _)
  intro i a b
  have z := (KeySet.atIndex f (show i < r j from b)).trans (law _ _ b)
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at z
  exact z

def loom (a : Nat) (w : Word) (v : Nat → Word) (j : Nat) :=
  if j < a then List.range j else
  List.range a ++ Grove.level a w v (fun i => a+i) (j-a)

theorem ordered {a w v} (t : Grove.Tree a w v) : Threads (loom a w v) := by
  have ok (j) : Good (a+j) (Grove.level a w v (fun i => a+i) j) := by
    induction j with
    | zero => exact t.1
    | succ j ih =>
      rw [Grove.level]
      apply join (fun _ e => Nat.lt_succ_of_lt (ih _ e))
      intro x e
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp e
      have b := (t.2 j).1 i m
      unfold Stone.put
      split <;> omega
  have line (i) : Good i (List.range i) := fun _ m => List.mem_range.mp m
  constructor
  · intro j
    unfold loom
    split
    · exact line _
    have e := ok (j-a)
    rw [show a+(j-a)=j by omega] at e
    exact join (fun x m => Nat.lt_of_lt_of_le (line a x m) (by omega)) e
  intro j
  by_cases q : j+1 < a
  · exact ⟨[],by rw [loom,ite_eq_left q,loom,ite_eq_left (by omega),List.range_succ]⟩
  by_cases l : j < a
  · obtain rfl : a = j+1 := by omega
    exact ⟨w,by simp [loom, List.range_succ,Grove.level]⟩
  obtain ⟨u,m⟩ := (t.2 (j-a)).2
  refine ⟨u.map (Stone.put a j),?_⟩
  rw [loom,ite_eq_right q,loom,ite_eq_right l,show j+1-a=j-a+1 by omega,
    Grove.level,Grove.plug,m,List.map_cons,show a+(j-a)=j by omega,List.append_assoc]
  simp [Stone.put]

theorem weave {a w v} (t : Grove.Tree a w v) :
    ∃ p : Partition, p.Fixed a ∧ ∀ j, p.pre (a+j) =
      List.range a ++ Grove.level a w v (fun i => a+i) j := by
  obtain ⟨p,h⟩ := realize (ordered t)
  refine ⟨p,fun i b => ?_,fun j => ?_⟩
  · rw [← p.len,h,loom,ite_eq_left b,List.length_range]
  rw [h,loom,ite_eq_right (by omega),Nat.add_sub_cancel_left]

end Dual

end
end TreeColors

/- ColorTag.lean -/
/-! Stabilize the colour after the last block is introduced.
One word tree handles every assignment to the earlier positions. -/
namespace TreeColors
noncomputable section
namespace Dual
open Alphabet Ramsey

def tag (p : Partition) (a : Nat) := (List.range a).map p.name
def paint (C : Paint) (w u : Word) := C (u ++ w.map (fun i => u.getD i 0))

theorem tagEntry (p : Partition) {i a} (b : i < a) : (tag p a).getD i 0 = p.name i := by
  simp [List.getD_eq_getElem?_getD,tag,b]

theorem sameTag {p q : Partition} {k d} (cut : p.cut k = d) (e : p.pre k = q.pre k) :
    tag p (d+1) = tag q (d+1) := by
  apply List.map_congr_left
  intro i m
  have a := List.mem_range.mp m
  by_cases b : i = p.cut k
  · rw [b,p.hit,Partition.cutEq e,q.hit]
  exact Partition.agree e i (by omega)

theorem tagMenu {p : Partition} {k d} (cut : p.cut k = d) :
    tag p (d+1) ∈ menu (k+1) (d+1) := by
  apply has _ (by simp [tag])
  intro i m
  obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
  have a := List.mem_range.mp r
  have b : p.cut k < p.cut (k+1) := p.inc (Nat.lt_succ_self k)
  exact p.before _ _ (by omega)

theorem place {a w v} {C : Paint} (p : Partition) (t : Grove.Tree a w v) (f j) (u : ∀ i, i < j → f i < a) :
    paint C (Grove.level a w v f j) (tag p a) =
    C (tag p a ++ (Grove.level a w v f j).map p.name)
    := by
  unfold paint
  apply congrArg (fun z => C (tag p a ++ z))
  apply List.map_congr_left
  intro i m
  exact tagEntry p (Grove.sound t j u i m)

theorem interchangeable {a w v} (p : Partition) (f g : Rate)
    (e : ∀ i, p.name (f i) = p.name (g i)) (j) :
    (Grove.level a w v f j).map p.name = (Grove.level a w v g j).map p.name := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Grove.level,Grove.level,List.map_append,List.map_append,ih]
    apply congrArg (List.append _)
    unfold Grove.plug
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,Stone.put]
    split
    · exact e _
    rfl

theorem trace {k d w v} {C : Paint} {p H : Partition}
    (t : Grove.Tree (d+1) w v)
    (m : ∀ j, H.pre (d+1+j) =
      List.range (d+1) ++ Grove.level (d+1) w v (fun i => d+1+i) j)
    (cut : p.cut k = d) :
    ∃ j f, (∀ i, i < j → f i < d+1) ∧
      C ((p.comp H).pre (k+1)) = paint C (Grove.level (d+1) w v f j) (tag p (d+1)) := by
  have b : p.cut k < p.cut (k+1) := p.inc (Nat.lt_succ_self k)
  let j := p.cut (k+1) - (d+1)
  let f := fun i => p.cut (p.name (d+1+i))
  have u (i) (h : i < j) : f i < d+1 := by
    have z := p.before (d+1+i) (k+1) (by unfold j at h; omega)
    exact Nat.lt_succ_of_le (Nat.le_trans (weak p.inc (Nat.le_of_lt_succ z)) (Nat.le_of_eq cut))
  have y : d+1+j = p.cut (k+1) := by unfold j;omega
  refine ⟨j,f,u,?_⟩
  have r : (p.comp H).pre (k+1) = (H.pre (p.cut (k+1))).map p.name := by
    unfold Partition.pre
    rw [mapChunk];rfl
  rw [r,← y,m,List.map_append,place p t f j u,
    interchangeable (a:=d+1) (w:=w) (v:=v) p (fun i => d+1+i) f (fun i => (p.hit _).symm) j]
  rfl

def Clear (C : Paint) (k d : Nat) (H : Partition) :=
  ∀ p q : Partition, p.cut k = d → p.pre k = q.pre k →
    C ((p.comp H).pre (k+1)) = C ((q.comp H).pre (k+1))

theorem smooth (k d n : Nat) (C : Paint) (b : ∀ w, C w < n) :
    ∃ H : Partition, H.Fixed (d+1) ∧ Clear C k d H := by
  let L := menu (k+1) (d+1)
  let D := fun w => L.map (paint C w)
  have col (w) : D w ∈ charts (List.range n) L :=
    chart _ _ (fun _ => List.mem_range.mpr (b _))
  obtain ⟨w,v,t,c,u⟩ := Grove.infinite (d+1) D _ col
  obtain ⟨H,r,m⟩ := weave t
  refine ⟨H,r,?_⟩
  intro p q e z
  have y := (Partition.cutEq z).symm.trans e
  obtain ⟨i,f,a,l⟩ := trace (C:=C) t m e
  obtain ⟨j,g,s,h⟩ := trace (C:=C) t m y
  rw [l,h,sameTag e z]
  exact List.map_inj_left.mp ((u i f a).trans (u j g s).symm) _ (tagMenu y)

end Dual

end
end TreeColors

/- ColorFusion.lean -/
/-! Fuse the successive refinements. Stage d stabilizes every cut at
or below d. The final partition is determined by its finite prefixes. -/
namespace TreeColors
open Classical
noncomputable section
namespace Dual
open Alphabet Ramsey Partition

theorem chunkSplit (f : Rate) (i j) (h : i < j) :
    ∃ u, chunk j f = chunk i f ++ f i :: u := by
  induction i generalizing f j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact ⟨_,rfl⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨u,e⟩ := ih (fun t => f (t+1)) j (by omega)
      exact ⟨u,by rw [chunk,chunk,e];rfl⟩

theorem threads (p : Partition) : Threads p.pre := by
  refine ⟨p.colors,?_⟩
  intro i
  obtain ⟨u,e⟩ := chunkSplit p.name (p.cut i) (p.cut (i+1)) (p.inc (Nat.lt_succ_self i))
  rw [p.hit] at e
  exact ⟨u,e⟩

def Stable (C : Paint) (k d : Nat) (p : Partition) :=
  ∀ i, i < d → Clear C k i p

theorem advance {C k d n} (b : ∀ w, C w < n)
    {P} (h : Stable C k d P) :
    ∃ T, Stable C k (d+1) T ∧ ∀ i, i ≤ d → T.pre i = P.pre i := by
  obtain ⟨H,m,s⟩ := smooth k d n (C ∘ P.expand) (fun _ => b _)
  refine ⟨H.comp P,?_,?_⟩
  · intro i l p q a e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|r
    · have g := s p q a e
      simp only [Function.comp_apply,merge] at g
      exact g
    have j := (cutEq e).symm.trans a
    exact h _ r (p.comp H) (q.comp H) (by
      rw [← len,keep m (show p.cut k < d+1 by omega),len,a])
      (by rw [keep m (show p.cut k < d+1 by omega),keep m (show q.cut k < d+1 by omega),e])
  intro i a
  rw [← merge,show H.pre i = List.range i from ?_]
  · rw [expand,List.length_range]
    exact List.map_congr_left (f:=fun j => (List.range i).getD j 0) (g:=id)
      (l:=P.pre i) (by
        intro j t
        have u := P.colors i j t
        simp [List.getD_eq_getElem?_getD,u]) |>.trans (List.map_id _)
  unfold pre
  rw [m i (by omega)]
  apply List.ext_getElem (by simp [lengthChunk])
  intro j x y
  have u := List.length_range (n:=i)
  have w : j < i := by omega
  have r := KeySet.atIndex H.name w
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem x,fixedName m j (by omega)] at r
  exact r.trans (List.getElem_range y).symm

theorem fuse {n} (k : Nat) (C : Paint) (b : ∀ w, C w < n) :
    ∃ p : Partition, ∀ i, Clear C k i p := by
  let Stage := fun d => Subtype (Stable C k d)
  let step := fun d (s : Stage d) => advance b s.property
  let state : (d : Nat) → Stage d := Nat.rec
    (motive:=Stage) ⟨Partition.trivial,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    (fun d s => ⟨choose (step d s),(choose_spec (step d s)).1⟩)
  let p := fun d => (state d).val
  have next (d i) (a : i ≤ d) : (p (d+1)).pre i = (p d).pre i :=
    (choose_spec (step d (state d))).2 i a
  have late (i d) (a : i ≤ d) : (p d).pre i = (p i).pre i := by
    induction a with
    | refl => rfl
    | step _ ih => exact (next _ _ (by omega)).trans ih
  have t : Threads (fun i => (p i).pre i) := by
    refine ⟨fun i => (p i).colors i,?_⟩
    intro i
    obtain ⟨u,r⟩ := (threads (p (i+1))).2 i
    exact ⟨u,r.trans (by rw [next i i (Nat.le_refl _)])⟩
  obtain ⟨P,e⟩ := realize t
  have link (q : Partition) (d) (h : q.cut (k+1) ≤ d) :
      (q.comp P).pre (k+1) = (q.comp (p d)).pre (k+1) := by
    rw [← merge,← merge,expand,expand,len,e,late _ _ h]
  refine ⟨P,?_⟩
  intro i q r a g
  let d := q.cut (k+1)+r.cut (k+1)+i+1
  rw [link q d (by unfold d;omega),link r d (by unfold d;omega)]
  exact (state d).property i (by unfold d;omega) q r a g

def Mono (C : Paint) (k : Nat) (p : Partition) (c : Nat) :=
  ∀ q : Partition, C ((q.comp p).pre k) = c

theorem infinite (k : Nat) {n} (C : Paint) (b : ∀ w, C w < n) :
    ∃ p c, Mono C k p c := by
  induction k generalizing C with
  | zero =>
    refine ⟨Partition.trivial,C [],?_⟩
    intro q
    rw [pre,first,chunk]
  | succ k ih =>
    obtain ⟨P,t⟩ := fuse k C b
    let rep := fun w : Word => if h : ∃ q : Partition, q.pre k = w then choose h else Partition.trivial
    let D := fun w => C (((rep w).comp P).pre (k+1))
    obtain ⟨Q,c,u⟩ := ih D (fun _ => b _)
    refine ⟨Q.comp P,c,?_⟩
    intro q
    let w := (q.comp Q).pre k
    have z : ∃ r : Partition, r.pre k = w := ⟨q.comp Q,rfl⟩
    have y : (rep w).pre k = w := by
      unfold rep
      rw [dite_eq_left z]
      exact choose_spec z
    exact (t _ (q.comp Q) (rep w) rfl y.symm).trans (u q)

end Dual

end
end TreeColors

/- ColorCoarsen.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Dual
open Alphabet Ramsey

def marks (p : Partition) (i : Nat) := p.cut (i+1)
def bound (n k : Nat) (p : Partition) := n + p.cut 1 + k
def Found (n k N : Nat) (C : Paint) :=
  ∃ p : Partition, p.cut (bound n k p) < N ∧
    ∃ c, ∀ q : Partition, q.cut k ≤ bound n k p → C ((q.comp p).pre k) = c
def Counter (n k d N : Nat) :=
  ∃ C, (∀ w, C w < d) ∧ ¬Found n k N C
def run (n k d : Nat) := peak (Counter n k d)

end Dual

def thirtyThirdEntry := Dual.run thirtySecondEntry thirtySecondEntry thirtySecondEntry

namespace Dual
open Alphabet Ramsey

def display (X : Nat → Paint) : Paint := fun w => X w.length w
def Prefix (n k d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < d) ∧ X i = clip (menu k i) C) ∧
    ¬Found n k N (display X)

theorem menus (n k d) : Menus (Prefix n k d) := by
  constructor
  · intro i m x y le e z
    constructor
    · intro j h
      rw [← e _ h]
      exact z.1 j (by omega)
    rintro ⟨p,g,c,s⟩
    apply z.2
    refine ⟨p,Nat.lt_of_lt_of_le g le,c,?_⟩
    intro q b
    have a : ((q.comp p).pre k).length < i := by
      rw [Partition.len]
      exact Nat.lt_of_le_of_lt (weak p.inc b) g
    unfold display
    rw [e _ a]
    exact s _ b
  intro i
  obtain ⟨L,t⟩ := tables (menu k i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,b,e⟩ := p.1 i l
  rw [e];exact t C b

theorem exactRun {d} (n k) (h : 0 < d) : Peak (Counter n k d) (run n k d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n k d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Prefix n k d m X := by
      obtain ⟨m,a,C,b,t⟩ := u j
      refine ⟨m,a,fun i => clip (menu k i) C,fun _ _ => ⟨C,b,rfl⟩,?_⟩
      rintro ⟨p,e,c,y⟩
      apply t
      refine ⟨p,e,c,?_⟩
      intro q b
      have a := y q b
      simp only [display,clip] at a
      rwa [ite_eq_left (has ((q.comp p).colors k) (Nat.le_refl _))] at a
    obtain ⟨X,H⟩ := compactPlay (menus n k d) many
    have b (w) : display X w < d := by
      obtain ⟨C,t,e⟩ := (H (w.length+1)).1 w.length (Nat.lt_succ_self _)
      unfold display
      rw [e]
      unfold clip;split
      · exact t _
      exact h
    obtain ⟨p,c,y⟩ := infinite k _ b
    exact (H (p.cut (bound n k p)+1)).2 ⟨p,Nat.lt_succ_self _,c,fun q _ => y q⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => h,fun ⟨_,w,_⟩ => Nat.not_lt_zero _ w⟩

theorem chooseCuts {f : Rate} (l : Increases f) :
    ∃ p : Partition, ∀ i, p.cut (i+1) = f i+1 := by
  let u := fun i => if h : ∃ j, f j+1 = i then choose h + 1 else 0
  let v := fun i => match i with
    | 0 => 0
    | j+1 => f j + 1
  have hit (i) : u (v i) = i := by
    cases i with
    | zero => simp [u,v]
    | succ i =>
      have s : ∃ j, f j+1 = f i+1 := ⟨i,rfl⟩
      change u (f i+1) = i+1
      rw [show u (f i+1) = choose s + 1 from dite_eq_left s]
      have a := choose_spec s
      rcases Nat.lt_trichotomy (choose s) i with b|b|b
      · have := l b;omega
      · rw [b]
      have := l b;omega
  have before (i j) (e : i < v j) : u i < j := by
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ e)
    | succ j =>
      change i < f j+1 at e
      unfold u
      split
      · rename_i t
        have a := choose_spec t
        exact Nat.succ_lt_succ (reflect l (by omega))
      omega
  exact ⟨⟨u,v,hit,before⟩,fun _ => rfl⟩

theorem indices {p q : Partition} {k} (e : p.pre k = q.pre k) {i} (l : i < k) :
    p.cut i ≤ q.cut i := by
  apply Nat.le_of_not_gt
  intro t
  have z := p.before (q.cut i) i t
  rw [Partition.agree e _ (Nat.lt_trans t (p.inc l)),q.hit] at z
  exact Nat.lt_irrefl _ z

theorem sameMarks {p q : Partition} {k} (e : p.pre k = q.pre k) :
    chunk k (marks p) = chunk k (marks q) := by
  apply KeySet.sameChunk
  intro i b
  rcases Nat.eq_or_lt_of_le b with a|a
  · change i+1 = k at a
    unfold marks
    rw [a,Partition.cutEq e]
  exact Nat.le_antisymm (indices e a) (indices e.symm a)

def read (C : Paint) (k : Nat) : Paint := fun w =>
  if h : ∃ p : Partition, p.pre k = w then C (chunk k (marks (choose h))) else 0

theorem readOff (C k p) : read C k (Partition.pre p k) = C (chunk k (marks p)) := by
  have e : ∃ q : Partition, q.pre k = p.pre k := ⟨p,rfl⟩
  rw [read,dite_eq_left e,sameMarks (choose_spec e)]

theorem fromRamsey {n k d} (a : 0 < k) (b : 0 < d) : Ramsey.run n k d ≤ run n k d := by
  obtain ⟨C,z,h⟩ := (Ramsey.exactRun (n:=n) a b).1
  apply (exactRun n k b).2
  refine ⟨read C k,fun w => ?_,?_⟩
  · unfold read;split
    · exact z _
    exact b
  rintro ⟨p,e,c,v⟩
  apply h
  have same : demand n k (marks p) = bound n k p := rfl
  have u : 0 < bound n k p := by unfold bound;omega
  refine ⟨marks p,fun _ _ i => p.inc (Nat.succ_lt_succ i),?_,c,?_⟩
  · rw [same,marks,Nat.sub_add_cancel u]
    exact e
  intro g l r
  obtain ⟨q,t⟩ := chooseCuts l
  have y : q.cut k ≤ bound n k p := by
    rw [same] at r
    have j := t (k-1)
    rw [Nat.sub_add_cancel a] at j
    omega
  have w := v q y
  have m : marks (q.comp p) = marks p ∘ g :=
    funext (fun i => congrArg p.cut (t i))
  rwa [readOff,m] at w

theorem lower {n} (p : 4 ≤ n) : PlotScale.unit n < run n n n :=
  Nat.lt_of_lt_of_le (Vectors.above n p) (Nat.le_trans
    (Ramsey.fromVector (by omega : 0 < n) (by omega : 2 ≤ n)) (fromRamsey (by omega) (by omega)))

end Dual

theorem thirtySecondLarge : 256 ≤ thirtySecondEntry :=
  Nat.le_trans thirtyFirstLarge (Nat.le_of_lt thirtySecondWins)

namespace PlotScale
theorem thirtyThirdJump : unit thirtySecondEntry < thirtyThirdEntry :=
  Dual.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtySecondLarge)
end PlotScale

theorem thirtyThirdWins : thirtySecondEntry < thirtyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtySecondLarge)) PlotScale.thirtyThirdJump

end
end TreeColors

/- ColorBinary.lean -/
/-! Colour reduced binary matrices by their column words. A column
is a natural number with the first row in the least significant bit. -/
namespace TreeColors
noncomputable section
namespace Binary
open Ramsey

structure Basis (m L : Nat) where
  col : Rate
  pos : Rate
  bound : ∀ i, i < L → col i < 2^m
  fits : ∀ i, i < m → pos i < L
  pivot : ∀ i, i < m → col (pos i) = 2^i
  early : ∀ i, i < m → ∀ j, j < pos i → col j < 2^i

def applyBits (c : Rate) : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,x => if x < 2^m then applyBits c m x
    else c m ^^^ applyBits c m (x-2^m)

def image {k m L} (B : Basis k m) (A : Basis m L) :=
  chunk L (applyBits B.col m ∘ A.col)
def Found (n k N : Nat) (C : Paint) :=
  ∃ m L, ∃ A : Basis m L, L < N ∧ m = n + A.pos 0 + k ∧
    ∃ c, ∀ B : Basis k m, C (image B A) = c
def Counter (n k d N : Nat) :=
  ∃ C, (∀ w, C w < d) ∧ ¬Found n k N C
def run (n k d : Nat) := peak (Counter n k d)

end Binary

def thirtyFourthEntry := Binary.run thirtyThirdEntry thirtyThirdEntry thirtyThirdEntry

namespace Binary

theorem up : Increases (fun i => 2^i) :=
  fun _ _ h => Nat.pow_lt_pow_right (by decide) h

theorem xorRise {r x : Nat} (b : x < 2^r) : 2^r ^^^ x = 2^r+x := by
  have g := Nat.two_pow_add_eq_or_of_lt b 1
  rw [Nat.mul_one] at g
  rw [g]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : r = i
  · subst i
    have h : x.testBit r = false := by rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt b];rfl
    simp [h]
  simp [e]

theorem zero (c m) : applyBits c m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [applyBits,ite_eq_left (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^m),ih]

theorem low {m r x} (c : Rate) (b : x < 2^r) (h : r ≤ m) :
    applyBits c m x = applyBits c r x := by
  induction h with
  | refl => rfl
  | @step j l ih =>
    rw [applyBits,ite_eq_left (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) l)),ih]

theorem single {m i} (c : Rate) (h : i < m) : applyBits c m (2^i) = c i := by
  rw [low (r:=i+1) c (up (Nat.lt_succ_self i)) h,applyBits,
    ite_eq_right (Nat.lt_irrefl _),Nat.sub_self,zero,Nat.xor_zero]

theorem small {m r} (c : Rate) (h : ∀ i, i < m → c i < 2^r) (x) (b : x < 2^m) :
    applyBits c m x < 2^r := by
  induction m generalizing x with
  | zero => exact Nat.pow_pos (by decide)
  | succ m ih =>
    rw [applyBits]
    specialize ih (fun i t => h i (by omega))
    rw [Nat.pow_succ] at b
    split
    · exact ih x ‹_›
    exact Nat.xor_lt_two_pow (h _ (Nat.lt_succ_self _)) (ih _ (by omega))

end Binary

end
end TreeColors

/- ColorVisit.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Binary
open Dual Ramsey

structure Visits (f : Rate) (m r : Nat) : Prop where
  bound : ∀ i, i < 2^m → f i < 2^r
  first : ∀ y, y < 2^r → ∃ i, i < 2^m ∧ f i = y ∧ ∀ t, t < i → f t < y

variable {k m L r t : Nat} {c : Rate}

theorem firstHalf (h : Visits (applyBits c m) m r) {y} (a : y < 2^r) :
    ∃ i, i < 2^(m+1) ∧ applyBits c (m+1) i = y ∧
        ∀ t, t < i → applyBits c (m+1) t < y := by
  obtain ⟨i,p,e,u⟩ := h.first y a
  exact ⟨i,Nat.lt_trans p (up (Nat.lt_succ_self _)),
    (low c p (Nat.le_succ _)).trans e,fun t b => by
      rw [low c (Nat.lt_trans b p) (Nat.le_succ _)];exact u t b⟩

theorem stays (h : Visits (applyBits c m) m r) (b : c m < 2^r) :
    Visits (applyBits c (m+1)) (m+1) r := by
  refine ⟨?_,fun _ => firstHalf h⟩
  intro i l
  rw [applyBits]
  rw [Nat.pow_succ] at l
  split
  · exact h.bound i ‹_›
  exact Nat.xor_lt_two_pow b (h.bound _ (by omega))

theorem opens (h : Visits (applyBits c m) m r) (b : c m = 2^r) :
    Visits (applyBits c (m+1)) (m+1) (r+1) := by
  have a (i) (p : i < 2^m) : applyBits c (m+1) (2^m+i) =
      2^r + applyBits c m i := by
    rw [applyBits,ite_eq_right (by omega),Nat.add_sub_cancel_left,b,xorRise (h.bound i p)]
  constructor
  · intro i l
    rw [Nat.pow_succ] at l ⊢
    by_cases u : i < 2^m
    · rw [low c u (Nat.le_succ _)]
      have := h.bound i u;omega
    have g : i-2^m < 2^m := by omega
    have := h.bound _ g
    have eq := a _ g
    rw [Nat.add_sub_cancel' (by omega)] at eq
    omega
  intro y l
  by_cases u : y < 2^r
  · exact firstHalf h u
  rw [Nat.pow_succ] at l
  obtain ⟨i,g,e,p⟩ := h.first (y-2^r) (by omega)
  refine ⟨2^m+i,by rw [Nat.pow_succ];omega,by rw [a i g,e];omega,?_⟩
  intro t f
  by_cases z : t < 2^m
  · rw [low c z (Nat.le_succ _)]
    have := h.bound t z;omega
  have v := p (t-2^m) (by omega)
  have eq := a (t-2^m) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at eq
  omega

theorem Basis.ordered (B : Basis k m) {i j} (a : i < j) (b : j < k) :
    B.pos i < B.pos j := by
  apply Nat.lt_of_not_ge
  intro e
  have u := B.pivot j b
  have v : 2^i < 2^j := up a
  rcases Nat.eq_or_lt_of_le e with d|d
  · rw [d,B.pivot _ (by omega)] at u;omega
  have := B.early i (by omega) _ d
  omega

def Crossed (B : Basis k m) (t r : Nat) :=
  r ≤ k ∧ (∀ i, i < r → B.pos i < t) ∧ (∀ i, r ≤ i → i < k → t ≤ B.pos i)

theorem visit (B : Basis k m) (t : Nat) (a : t ≤ m) :
    ∃ r, Crossed B t r ∧ Visits (applyBits B.col t) t r := by
  induction t with
  | zero =>
    refine ⟨0,⟨Nat.zero_le _,by simp,fun _ _ _ => Nat.zero_le _⟩,fun _ _ => by simp [applyBits],?_⟩
    intro y b
    exact ⟨0,by decide,by simp [applyBits];omega,by simp⟩
  | succ t ih =>
    obtain ⟨r,⟨l,c,d⟩,h⟩ := ih (by omega)
    by_cases u : r < k
    · have z := d r (Nat.le_refl _) u
      rcases Nat.eq_or_lt_of_le z with e|e
      · refine ⟨r+1,⟨u,?_,?_⟩,opens h (e.symm ▸ B.pivot r u)⟩
        · intro i o
          by_cases q : i=r
          · subst i;omega
          exact Nat.lt_succ_of_lt (c i (by omega))
        intro i o v
        have := B.ordered (by omega : r < i) v
        omega
      refine ⟨r,⟨l,fun i q => Nat.lt_succ_of_lt (c i q),?_⟩,stays h (B.early r u t e)⟩
      intro i o v
      rcases Nat.eq_or_lt_of_le o with rfl|q
      · exact e
      exact Nat.le_trans e (Nat.le_of_lt (B.ordered q v))
    have b : r = k := by omega
    subst r
    exact ⟨k,⟨l,fun i q => Nat.lt_succ_of_lt (c i q),by intros;omega⟩,stays h (B.bound t a)⟩

theorem complete (B : Basis k m) : Visits (applyBits B.col m) m k := by
  obtain ⟨r,⟨l,_,t⟩,p⟩ := visit B m (Nat.le_refl m)
  rcases Nat.eq_or_lt_of_le l with rfl|a
  · exact p
  exact False.elim (Nat.not_lt_of_ge (t _ (Nat.le_refl r) a) (B.fits r a))

theorem rigid {f : Rate} (h : Visits f m k) :
    ∃ q : Partition, q.cut (2^k) = 2^m ∧ Agree (2^m) q.name f := by
  let u := fun i => if i < 2^m then f i else 2^k+(i-2^m)
  let v := fun j => if p : j < 2^k then choose (h.first j p) else 2^m+(j-2^k)
  have hit (i) : u (v i) = i := by
    by_cases p : i < 2^k
    · obtain ⟨z,y,_⟩ := choose_spec (h.first i p)
      unfold u v
      rw [dite_eq_left p,ite_eq_left z,y]
    unfold u v
    rw [dite_eq_right p,ite_eq_right (by omega)];omega
  have before (i j) (b : i < v j) : u i < j := by
    by_cases p : j < 2^k
    · obtain ⟨z,_,d⟩ := choose_spec (h.first j p)
      unfold v at b
      rw [dite_eq_left p] at b
      unfold u
      rw [ite_eq_left (by omega)]
      exact d i b
    unfold v at b
    rw [dite_eq_right p] at b
    unfold u
    split
    · exact Nat.lt_of_lt_of_le (h.bound _ ‹_›) (by omega)
    omega
  refine ⟨⟨u,v,hit,before⟩,?_,fun i l => ite_eq_left l⟩
  change v (2^k) = _
  simp [v]

end Binary

end
end TreeColors

/- ColorSubspace.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Binary
open Ramsey

variable {n k m L d : Nat}

def compose (B : Basis k m) (A : Basis m L) : Basis k L where
  col := applyBits B.col m ∘ A.col
  pos := A.pos ∘ B.pos
  bound := fun i b => small _ B.bound _ (A.bound i b)
  fits := fun i b => A.fits _ (B.fits i b)
  pivot := fun i b => by
    simp only [Function.comp_apply,A.pivot _ (B.fits i b),
      single B.col (B.fits i b),B.pivot i b]
  early := fun i b j t => by
    have a := A.early (B.pos i) (B.fits i b) j t
    change applyBits B.col m (A.col j) < _
    rw [low _ a (Nat.le_of_lt (B.fits i b))]
    exact small _ (B.early i b) _ a

def columns (p : Dual.Partition) (m) : Basis m (p.cut (2^m)) where
  col := p.name
  pos := fun i => p.cut (2^i)
  bound := fun i => p.before i _
  fits := fun _ h => p.inc (up h)
  pivot := fun _ _ => p.hit _
  early := fun _ _ j => p.before j _

theorem geometric {C : Paint} (b : ∀ w, C w < d) (n k : Nat) :
    ∃ N, Found n k N C := by
  obtain ⟨p,c,g⟩ := Dual.infinite (2^k) C b
  let m := n + p.cut 1 + k
  refine ⟨p.cut (2^m)+1,m,p.cut (2^m),columns p m,Nat.lt_succ_self _,rfl,c,?_⟩
  intro B
  obtain ⟨q,u,e⟩ := rigid (complete B)
  have r : image B (columns p m) = (q.comp p).pre (2^k) := by
    change chunk _ (applyBits B.col m ∘ p.name) =
      chunk (p.cut (q.cut (2^k))) (q.name ∘ p.name)
    rw [u]
    apply KeySet.sameChunk
    exact fun i h => (e _ (p.before i _ h)).symm
  rw [r,g]

def display (X : Nat → Paint) : Paint := fun w => X w.length w
def Prefix (n k d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < d) ∧ X i = clip (Alphabet.menu (2^k) i) C) ∧
    ¬Found n k N (display X)

theorem menus (n k d) : Menus (Prefix n k d) := by
  constructor
  · intro i m x y le e z
    constructor
    · intro j h
      rw [← e _ h]
      exact z.1 j (by omega)
    rintro ⟨r,l,A,g,h,c,s⟩
    apply z.2
    refine ⟨r,l,A,Nat.lt_of_lt_of_le g le,h,c,?_⟩
    intro B
    have a : (image B A).length < i := by rw [image,lengthChunk];exact g
    unfold display
    rw [e _ a]
    exact s B
  intro i
  obtain ⟨L,t⟩ := tables (Alphabet.menu (2^k) i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,b,e⟩ := p.1 i l
  rw [e];exact t C b

theorem exactRun (n k) (h : 0 < d) : Peak (Counter n k d) (run n k d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n k d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Prefix n k d m X := by
      obtain ⟨m,a,C,b,t⟩ := u j
      refine ⟨m,a,fun i => clip (Alphabet.menu (2^k) i) C,fun _ _ => ⟨C,b,rfl⟩,?_⟩
      rintro ⟨r,l,A,e,f,c,y⟩
      apply t
      refine ⟨r,l,A,e,f,c,?_⟩
      intro B
      have a := y B
      have good : Alphabet.Good (2^k) (image B A) := by
        intro i s
        obtain ⟨j,q,rfl⟩ := Alphabet.indexChunk s
        exact (compose B A).bound j q
      simp only [display,clip] at a
      rwa [ite_eq_left (Alphabet.has good (Nat.le_refl _))] at a
    obtain ⟨X,H⟩ := compactPlay (menus n k d) many
    have b (w) : display X w < d := by
      obtain ⟨C,t,e⟩ := (H (w.length+1)).1 w.length (Nat.lt_succ_self _)
      unfold display
      rw [e]
      unfold clip;split
      · exact t _
      exact h
    obtain ⟨N,s⟩ := geometric b n k
    exact (H N).2 s
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => h,fun ⟨_,_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

end Binary

end
end TreeColors

/- ColorAxes.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Binary
open Ramsey

variable {n k m L d : Nat}

theorem selectRows {g : Rate} (u : Increases g) (h : 0 < k) (b : g (k-1) < m) :
    ∃ B : Basis k m, B.pos = g := by
  let c := fun i => if t : ∃ j, j < k ∧ g j = i then 2^(choose t) else 0
  have hit (j) (z : j < k) : c (g j) = 2^j := by
    have e : ∃ t, t < k ∧ g t = g j := ⟨j,z,rfl⟩
    have l := (choose_spec e).2
    have r : choose e = j := Nat.le_antisymm
      (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (u a) l.symm))
      (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (u a) l))
    unfold c
    rw [dite_eq_left e,r]
  have small (i) (_ : i < m) : c i < 2^k := by
    unfold c
    split
    · rename_i t
      exact up (choose_spec t).1
    exact Nat.pow_pos (by decide)
  have early (j) (_ : j < k) (i) (t : i < g j) : c i < 2^j := by
    unfold c
    split
    · rename_i a
      exact up (reflect u (by rw [(choose_spec a).2];exact t))
    exact Nat.pow_pos (by decide)
  exact ⟨⟨c,g,small,fun _ l => Nat.lt_of_le_of_lt (weak u (by omega)) b,hit,early⟩,rfl⟩

def Basis.axis (A : Basis m L) : Rate := fun i => if i < m then A.pos i else L+i

theorem Basis.grows (A : Basis m L) : Increases A.axis := by
  intro i j h
  unfold axis
  by_cases y : j < m
  · rw [ite_eq_left (by omega),ite_eq_left y]
    exact A.ordered h y
  rw [ite_eq_right y]
  split
  · have t := A.fits i ‹_›;omega
  omega

def Match (k : Nat) (w : Alphabet.Word) (v : Alphabet.Word) :=
  ∃ A : Basis k w.length, chunk w.length A.col = w ∧ chunk k A.pos = v

theorem locate (A : Basis k L) : Match k (chunk L A.col) (chunk k A.pos) := by
  unfold Match
  generalize e : chunk L A.col = w
  have h : w.length = L := by rw [← e,lengthChunk]
  rw [h]
  exact ⟨A,e,rfl⟩

theorem same {w u v} (s : Match k w u) (t : Match k w v) : u = v := by
  obtain ⟨A,e,rfl⟩ := s
  obtain ⟨B,f,rfl⟩ := t
  have a (X Y : Basis k w.length) (p : chunk w.length X.col = chunk w.length Y.col)
      (i) (l : i < k) : Y.pos i ≤ X.pos i := by
    apply Nat.le_of_not_gt
    intro z
    have r := Y.early i l _ z
    have b := X.fits i l
    rw [← KeySet.atIndex Y.col b,← p,KeySet.atIndex _ b,X.pivot i l] at r
    exact Nat.lt_irrefl _ r
  exact KeySet.sameChunk (fun i l =>
    Nat.le_antisymm (a B A (f.trans e.symm) i l) (a A B (e.trans f.symm) i l))

def paint (C : Paint) (k : Nat) : Paint := fun w =>
  if h : ∃ v, Match k w v then C (choose h) else 0

theorem fromRamsey (a : 0 < k) (b : 0 < d) : Ramsey.run n k d ≤ run n k d := by
  obtain ⟨C,z,h⟩ := (Ramsey.exactRun (n:=n) a b).1
  apply (exactRun n k b).2
  refine ⟨paint C k,fun w => ?_,?_⟩
  · unfold paint;split
    · exact z _
    exact b
  rintro ⟨m,L,A,e,u,c,v⟩
  apply h
  have w : demand n k A.axis = m := by
    rw [demand,Basis.axis,ite_eq_left (by omega)];omega
  refine ⟨A.axis,A.grows,?_,c,?_⟩
  · rw [w,Basis.axis,ite_eq_left (by omega)]
    exact Nat.lt_trans (A.fits _ (by omega)) e
  intro g l r
  rw [w] at r
  obtain ⟨B,y⟩ := selectRows l a r
  have t : Match k (image B A) (chunk k (A.axis ∘ g)) := by
    have eq : chunk k (A.axis ∘ g) = chunk k (compose B A).pos := by
      apply KeySet.sameChunk
      intro i b
      change A.axis (g i) = A.pos (B.pos i)
      rw [← y,Basis.axis,ite_eq_left (B.fits i b)]
    rw [eq]
    exact locate (compose B A)
  have l := v B
  have m : ∃ u, Match k (image B A) u := ⟨_,t⟩
  rwa [paint,dite_eq_left m,same (choose_spec m) t] at l

theorem lower {n} (p : 4 ≤ n) : PlotScale.unit n < run n n n :=
  Nat.lt_of_lt_of_le (Vectors.above n p) (Nat.le_trans
    (Ramsey.fromVector (by omega : 0 < n) (by omega : 2 ≤ n)) (fromRamsey (by omega) (by omega)))

end Binary

theorem thirtyThirdLarge : 256 ≤ thirtyThirdEntry :=
  Nat.le_trans thirtySecondLarge (Nat.le_of_lt thirtyThirdWins)

namespace PlotScale
theorem thirtyFourthJump : unit thirtyThirdEntry < thirtyFourthEntry :=
  Binary.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtyThirdLarge)
end PlotScale

theorem thirtyFourthWins : thirtyThirdEntry < thirtyFourthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtyThirdLarge)) PlotScale.thirtyFourthJump

end
end TreeColors

/- ColorPipeline.lean -/
/-! The upper tail of a random pipeline. Tokens are drawn uniformly
from a hexadecimal alphabet. All probabilities are integer comparisons. -/
namespace TreeColors
noncomputable section
namespace Pipeline
open Machine Expr

abbrev Tape := List Nat
abbrev Chain := List (Expr × Expr)

def text : Expr → Tape
  | zero => [0]
  | x => [1]
  | y => [2]
  | z => [3]
  | inc e => 4 :: text e
  | dec e => 5 :: text e
  | mul e f => 6 :: (text e ++ text f)
  | test e f g => 7 :: (text e ++ text f ++ text g)
  | call e f g => 8 :: (text e ++ text f ++ text g)

def body : Chain → Tape
  | [] => []
  | (p,e)::s => 9 :: (text p ++ text e ++ body s)

def packet (s : Chain) := body s ++ [10]

inductive Result : Chain → Nat → Nat → Prop
  | done {n} : Result [] n n
  | step {n p e m s r} : Eval p e n 0 0 m → Result s m r →
      Result ((p,e)::s) n r

def Output (n : Nat) (w : Tape) (r : Nat) :=
  ∃ s v, packet s ++ v = w ∧ Result s n r
def Tail (n b : Nat) (w : Tape) := ∃ r, b ≤ r ∧ Output n w r
def digits := List.range 16
def Safe (n b : Nat) :=
  ∀ t, 2^(n^2) * Lot.mass digits t (Tail n b) ≤ 16^t
def quantile (n : Nat) := minimum (Safe n)

end Pipeline

def thirtyFifthEntry := Pipeline.quantile thirtyFourthEntry

namespace Pipeline
open Machine Expr

theorem size (e : Expr) : (text e).length = cost e := by
  induction e <;> simp_all [cost,text,Nat.add_assoc]

theorem tiny (e : Expr) : ∀ i ∈ text e, i < 10 := by
  induction e <;> simp_all [text] <;> grind

theorem tokens (s) : ∀ i ∈ body s, i < 10 := by
  induction s with
  | nil => simp [body]
  | cons a s ih =>
    cases a
    simp only [body,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨by decide,⟨tiny _,tiny _⟩,ih⟩

theorem readExpr {e f : Expr} {u v : Tape} (h : text e ++ u = text f ++ v) :
    e = f ∧ u = v := by
  induction e generalizing u f v <;> cases f <;> simp [text] at h
  all_goals first
  | exact ⟨rfl,h⟩
  | (rename_i ih _;obtain ⟨rfl,rfl⟩ := ih h;exact ⟨rfl,rfl⟩)
  | (rename_i a b _ _;obtain ⟨rfl,t⟩ := a h;obtain ⟨rfl,rfl⟩ := b t;exact ⟨rfl,rfl⟩)
  | (rename_i a b c _ _ _;obtain ⟨rfl,t⟩ := a h;obtain ⟨rfl,w⟩ := b t
     obtain ⟨rfl,rfl⟩ := c w;exact ⟨rfl,rfl⟩)

theorem decode {s t : Chain} {u v : Tape} (h : packet s ++ u = packet t ++ v) :
    s = t ∧ u = v := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact ⟨rfl,List.append_cancel_left h⟩
    | cons a t => cases a; simp [packet,body] at h
  | cons a s ih =>
    cases a
    cases t with
    | nil => simp [packet,body] at h
    | cons b t =>
      cases b
      simp [packet,body] at h
      obtain ⟨rfl,d⟩ := readExpr h
      obtain ⟨rfl,g⟩ := readExpr d
      obtain ⟨rfl,rfl⟩ := ih (t:=t) (by simpa [packet] using g)
      exact ⟨rfl,rfl⟩

theorem deterministic {s n u} (e : Result s n u) :
    ∀ {v}, Result s n v → u = v := by
  induction e with
  | done => intro _ h;cases h;rfl
  | step a _ ih =>
    intro _ h
    cases h with
    | step c d =>
      obtain rfl := Machine.unique a c
      exact ih d

theorem unambiguous {n w i j} (h : Output n w i) (p : Output n w j) : i = j := by
  obtain ⟨_,_,a,b⟩ := h
  obtain ⟨_,_,c,d⟩ := p
  obtain ⟨rfl,rfl⟩ := decode (a.trans c.symm)
  exact deterministic b d

end Pipeline

end
end TreeColors

/- ColorMassTail.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Pipeline
open Lot

def ten (k : Nat) (w : Tape) := ∀ i ∈ w.take k, i < 10

theorem prefixCount (k m : Nat) : mass digits (k+m) (ten k) = 10^k*16^m := by
  induction k with
  | zero =>
    have e : ten 0 = fun l => ∀ _ ∈ l, True := by funext l;simp [ten]
    rw [e,Nat.zero_add,product,total,Nat.pow_zero,Nat.one_mul]
    rfl
  | succ k ih =>
    have y : k+1+m = (k+m)+1 := by omega
    have a : tally digits (fun i => i < 10) = 10 := by
      change tally [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] _ = _
      simp [tally,sum]
    rw [y,mass,Nat.pow_succ,Nat.mul_comm (10^k),Nat.mul_assoc,← ih]
    calc
      _ = tally digits (fun i => i < 10) * mass digits (k+m) (ten k) := by
        rw [tally,← sumMul]
        apply congrArg (sum digits)
        funext x
        by_cases b : x < 10
        · have q : (fun l => ten (k+1) (x::l)) = ten k := by funext l;simp [ten,b]
          rw [q,ite_eq_left b,Nat.one_mul]
        have q : (fun l => ten (k+1) (x::l)) = fun _ => False := by
          funext l;simp [ten,b]
        rw [q,never,ite_eq_right b,Nat.zero_mul]
      _ = _ := by rw [a]

def cheap (k n b : Nat) := ∀ s, (packet s).length ≤ k → ∀ v, Result s n v → v < b

theorem caps (k n) : ∃ b, cheap k n b := by
  let l := words digits k
  obtain ⟨b,h⟩ := Machine.boundOn l (fun w v => Output n w v) (fun _ _ _ => unambiguous)
  refine ⟨b+1,?_⟩
  intro s a v t
  apply Nat.lt_succ_of_le
  apply h (packet s) _ _ ⟨s,[],List.append_nil _,t⟩
  apply wordsMem a
  intro i q
  apply List.mem_range.mpr
  rcases List.mem_append.mp q with m|m
  · exact Nat.lt_trans (tokens s i m) (by decide)
  rw [List.mem_singleton.mp m];decide

theorem longPacket {n b k w} (e : cheap k n b) (u : Tail n b w) :
    k ≤ List.length w ∧ ten k w := by
  obtain ⟨r,y,s,t,rfl,a⟩ := u
  have j : k < (packet s).length := Nat.lt_of_not_ge
    (fun f => Nat.not_lt_of_ge y (e s f r a))
  have p : k ≤ (body s).length := by simp [packet] at j;omega
  refine ⟨by rw [List.length_append];omega,?_⟩
  unfold ten packet
  rw [List.append_assoc,List.take_append_of_le_length p]
  exact fun i h => tokens s i (List.mem_of_mem_take h)

theorem upper {n b} (p : cheap (2*n^2) n b) : Safe n b := by
  intro t
  by_cases h : 2*n^2 ≤ t
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    have u : mass digits (2*n^2+m) (Tail n b) ≤ 10^(2*n^2)*16^m := by
      rw [← prefixCount]
      exact mono (fun _ e => (longPacket p e).2) _
    apply Nat.le_trans (Nat.mul_le_mul_left _ u)
    rw [← Nat.mul_assoc,Nat.pow_add,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have zero (k : Nat) (Q : Tape → Prop)
      (g : ∀ w, Q w → w.length ≠ k) : mass digits k Q = 0 := by
    induction k generalizing Q with
    | zero =>
      rw [mass,ite_eq_right (fun a => g [] a rfl)]
    | succ k ih =>
      rw [mass]
      have a : (fun i => mass digits k (fun w => Q (i::w))) = fun _ => 0 :=
        funext (fun i => ih _ (fun _ t b => g _ t (congrArg Nat.succ b)))
      rw [a]
      rfl
  rw [zero t _ (fun _ e => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge h)
      (longPacket p e).1)),Nat.mul_zero]
  exact Nat.zero_le _

theorem exactQuantile (n : Nat) : Safe n (quantile n) ∧ ∀ b, Safe n b → quantile n ≤ b := by
  obtain ⟨b,h⟩ := caps (2*n^2) n
  exact minimumSpec ⟨b,upper h⟩

end Pipeline

end
end TreeColors

/- ColorQuantile.lean -/
namespace TreeColors
noncomputable section
namespace Pipeline
open Machine Lot PlotScale

theorem contributes {l : Tape} {f : Nat → Nat} {x} (u : x ∈ l)
    (b : 0 < f x) : 0 < sum l f := by
  induction l with
  | nil => cases u
  | cons a l ih =>
    rw [sumStep]
    rcases List.mem_cons.mp u with e|r
    · subst a;omega
    have := ih r;omega

theorem nonzero {w : Tape} {P} (a : ∀ i ∈ w, i < 16) (r : P w) :
    0 < mass digits w.length P := by
  induction w generalizing P with
  | nil =>
    change 0 < mass digits 0 P
    rw [mass,ite_eq_left r];exact Nat.zero_lt_one
  | cons i w ih =>
    rw [List.length_cons,mass]
    have h := List.forall_mem_cons.mp a
    exact contributes (x:=i) (List.mem_range.mpr h.1) (ih (P:=fun l => P (i::l)) h.2 r)

theorem charged {n v s} (p : Result s n v) (a : 4*(packet s).length < n^2) :
    v < quantile n := by
  apply Nat.lt_of_not_ge
  intro e
  have h : Tail n (quantile n) (packet s) := ⟨v,e,s,[],List.append_nil _,p⟩
  have b : ∀ i ∈ packet s, i < 16 := by
    intro i q
    rcases List.mem_append.mp q with m|m
    · exact Nat.lt_trans (tokens s i m) (by decide)
    rw [List.mem_singleton.mp m];decide
  have small := Nat.le_trans (Nat.le_mul_of_pos_right _ (nonzero b h))
    ((exactQuantile n).1 (packet s).length)
  have large := Nat.pow_lt_pow_right (by decide : 1 < 2) a
  rw [Nat.pow_mul] at large
  exact Nat.not_lt_of_le small large

def leap (x : Nat) := repeatOp unit (unit x) x
def pipeline (n : Nat) : Chain := List.replicate n (routine,main)

theorem sizePipeline (n : Nat) : (body (pipeline n)).length = 42*n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [show pipeline (i+1) = (routine,main) :: pipeline i from List.replicate_succ,
      body,List.length_cons,List.length_append,List.length_append,size,size,exactSize,ih]
    omega

theorem compute (k n : Nat) (h : 4 ≤ n) : Result (pipeline k) n (repeatOp leap k n) := by
  induction k generalizing n with
  | zero => exact .done
  | succ i ih =>
    rw [show pipeline (i+1) = (routine,main) :: pipeline i from List.replicate_succ,
      Vectors.turn]
    exact .step (demonstration h) (ih _ (iterBound h _))

theorem deep {n} (b : 256 ≤ n) : repeatOp leap n (best n) < quantile n := by
  obtain ⟨p,e,c,h⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have m := Machine.lower (by omega : 64 ≤ n)
  have g : 4 ≤ best n := Nat.le_trans (iterBound (by omega) _) (Nat.le_of_lt m)
  apply charged (.step h (compute n (best n) g))
  rw [packet,List.length_append,body,List.length_cons,List.length_append,List.length_append,
    size,size,sizePipeline,List.length_singleton]
  have y := Nat.mul_le_mul_right n b
  rw [Nat.pow_two]
  omega

theorem first {x} (a : 4 ≤ x) {i} (q : 0 < i) : leap x ≤ repeatOp leap i x := by
  induction q with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [repeatOp]
    have t := iterBound a (unit x)
    change 4 ≤ leap x at t
    have m := Nat.le_trans t ih
    exact Nat.le_trans ih (Nat.le_of_lt (steps m (Nat.lt_trans (by omega) (rise m))))

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (best n) n < quantile n := by
  have b : 4 ≤ n := by omega
  have y := Nat.lt_trans (steps b (Nat.lt_trans (by omega) (rise b)))
    (Machine.lower (by omega : 64 ≤ n))
  have p : 4 ≤ best n := by omega
  have e : repeatOp unit (best n) n ≤ leap (best n) :=
    Calculus.repeatBound (fun _ _ s m => monotone s m) (fun _ a => Nat.le_of_lt (rise a))
      b (Nat.le_of_lt y) (Nat.le_of_lt (rise p))
  exact Nat.lt_of_le_of_lt (Nat.le_trans e (first p (by omega : 0 < n))) (deep h)

end Pipeline

theorem thirtyFourthLarge : 256 ≤ thirtyFourthEntry :=
  Nat.le_trans thirtyThirdLarge (Nat.le_of_lt thirtyFourthWins)

namespace PlotScale
theorem thirtyFifthJump : repeatOp unit (Machine.best thirtyFourthEntry) thirtyFourthEntry < thirtyFifthEntry :=
  Pipeline.lower thirtyFourthLarge
end PlotScale

theorem thirtyFifthWins : thirtyFourthEntry < thirtyFifthEntry := by
  have a := thirtyFourthLarge
  have b := Machine.lower (Nat.le_trans (by decide : 64 ≤ 256) a)
  have s : 4 ≤ thirtyFourthEntry := Nat.le_trans (by decide) a
  have g : 4 ≤ Machine.best thirtyFourthEntry := Nat.le_trans (PlotScale.iterBound s _) (Nat.le_of_lt b)
  exact Nat.lt_trans (PlotScale.steps s (by omega : 0 < Machine.best thirtyFourthEntry))
    PlotScale.thirtyFifthJump

end
end TreeColors

/- ColorThreshold.lean -/
/-! Threshold degree on bit streams. Multiplication by a single bit
and addition generate arbitrary finite sums of integer monomials. -/
namespace TreeColors
noncomputable section
namespace Threshold
open Query Scan

abbrev Form := Tape → Int
def gate (i : Nat) (p : Form) : Form := fun x => if x i then p x else 0
inductive Poly : Nat → Form → Prop
  | const {d} (c : Int) : Poly d (fun _ => c)
  | plus {d p q} : Poly d p → Poly d q → Poly d (fun x => p x + q x)
  | times {d p} (i : Nat) : Poly d p → Poly (d+1) (gate i p)

def sign (b : Bool) (z : Int) := if b then 0 < z else z < 0
def Realizes (f : Tape → Bool) (d : Nat) :=
  ∃ p, Poly d p ∧ ∀ x, sign (f x) (p x)
def Score (n : Nat) (b : Box) (d : Nat) :=
  Size n b ∧ ∃ f, Computes n b f ∧ Realizes f d ∧ ∀ e, Realizes f e → d ≤ e
def run (n : Nat) := peak (fun d => ∃ b, Score n b d)

end Threshold

def thirtySixthEntry := Threshold.run thirtyFifthEntry

namespace Threshold
open Query Scan

variable {p q : Form} {d e : Nat}

theorem Poly.step (h : Poly d p) : Poly (d+1) p := by
  induction h with
  | const c => exact .const c
  | plus _ _ l r => exact .plus l r
  | times i _ ih => exact .times i ih

theorem Poly.pad (h : Poly d p) (b : d ≤ e) : Poly e p := by
  induction b with
  | refl => exact h
  | step _ ih => exact ih.step

theorem Poly.neg (h : Poly d p) : Poly d (fun x => -p x) := by
  induction h with
  | const c => exact .const _
  | @plus _ f g _ _ l r =>
    rw [show (fun x => -(f x + g x)) = fun x => -f x + -g x from funext (fun x => by omega)]
    exact .plus l r
  | @times _ f i _ ih =>
    have a : (fun x => -gate i f x) = gate i (fun x => -f x) := by
      funext x;unfold gate; split <;> simp
    rw [a];exact .times i ih

def value (b : Bool) : Int := if b then 1 else -1

theorem represent (t : Query.Tree) : Poly (height t) (fun x => value (eval t x)) := by
  induction t with
  | leaf b => exact .const (value b)
  | ask i s t ih jh =>
    let v := fun x => value (eval t x) + -value (eval s x)
    have eq : (fun x => value (eval (.ask i s t) x)) =
        fun x => value (eval s x) + gate i v x := by
      funext x;rw [eval,gate];unfold v;split <;> omega
    rw [height,eq]
    have l := ih.pad (Nat.le_max_left _ (height t))
    exact .plus l.step (.times i (.plus (jh.pad (Nat.le_max_right ..)) l.neg))

theorem realize {f} (t : Query.Tree) (a : ∀ x, eval t x = f x) : Realizes f (height t) :=
  ⟨_,represent t,fun x => by rw [a];cases f x <;> simp [sign,value]⟩

theorem degree {n b f} (u : Size n b) (h : Computes n b f) :
    ∃ d, Score n b d := by
  obtain ⟨_,⟨t,r,rfl⟩,_⟩ := finiteDepth h
  obtain ⟨d,a,s⟩ := naturalsLeast _ ⟨_,realize t r⟩
  exact ⟨d,u,f,h,a,s⟩

theorem unique {n b d e} (g : Score n b d) (h : Score n b e) : d = e := by
  obtain ⟨_,f,⟨s,p,w⟩,l,m⟩ := g
  obtain ⟨_,f',⟨t,q,u⟩,v,r⟩ := h
  obtain rfl := Machine.unique p q
  have eq : f = f' := funext (fun x => uniqueWalk (w x) (u x))
  subst f'
  exact Nat.le_antisymm (m e v) (r d l)

theorem exactRun {n} (b : 2 ≤ n) : Peak (fun d => ∃ u, Score n u d) (run n) := by
  apply hasPeak (b:=Scan.best n)
  · rintro d ⟨u,l,f,c,_,y⟩
    obtain ⟨k,h⟩ := finiteDepth c
    have e := (exactBest b).2 k ⟨u,l,f,c,h⟩
    obtain ⟨t,r,rfl⟩ := h.1
    exact Nat.le_trans (y _ (realize t r)) e
  obtain ⟨u,l,_,c,_⟩ := (exactBest b).1
  obtain ⟨d,y⟩ := degree l c
  exact ⟨d,u,y⟩

def delta (i : Nat) (p : Form) : Form :=
  fun x => p (write i false x) - p (write i true x)

theorem Poly.fix (t : Poly d p) (i : Nat) (b) : Poly d (p ∘ write i b) := by
  induction t with
  | const z => exact .const z
  | plus _ _ a c => exact .plus a c
  | @times _ f j _ ih =>
    by_cases e : j = i
    · subst j
      cases b with
      | true =>
        have h : gate i f ∘ write i true = f ∘ write i true := by
          funext x;simp [gate,write]
        rw [h];exact ih.step
      | false =>
        have h : gate i f ∘ write i false = fun _ => 0 := by
          funext x;simp [gate,write]
        rw [h];exact .const 0
    have h : gate j f ∘ write i b = gate j (f ∘ write i b) := by
      funext x;simp [gate,write,e]
    rw [h];exact .times j ih

theorem Poly.flat (t : Poly d p) (h : d = 0) (x y) : p x = p y := by
  induction t with
  | const => rfl
  | plus _ _ a b => simp only [a h,b h]
  | times => omega

theorem Poly.drop (t : Poly d p) (i) : Poly (d-1) (delta i p) := by
  induction t with
  | const c =>
    have h : delta i (fun _ => c) = fun _ => 0 := by funext;simp [delta]
    rw [h];exact .const _
  | @plus _ f g _ _ a b =>
    have h : delta i (fun x => f x + g x) = fun x => delta i f x + delta i g x := by
      funext;simp only [delta];omega
    rw [h];exact .plus a b
  | @times d f j t ih =>
    by_cases e : j = i
    · subst j
      have h : delta i (gate i f) = fun x => -(f ∘ write i true) x := by
        funext;simp [delta,gate,write]
      rw [h];exact (t.fix i true).neg
    have h : delta i (gate j f) = gate j (delta i f) := by
      funext x
      cases b : x j <;> simp [delta,gate,write,b,e]
    rw [h]
    cases d with
    | zero =>
      have u : gate j (delta i f) = fun _ => 0 := by
        funext x;unfold gate delta;rw [t.flat rfl (write i false x) (write i true x)];simp
      rw [u];exact .const _
    | succ => exact .times j ih

end Threshold

end
end TreeColors

/- ColorParity.lean -/
namespace TreeColors
noncomputable section
namespace Threshold
open Query

def parity (x : Tape) (i : Nat) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => parity x (i+1) (b ^^ x i) k

theorem past (x : Tape) (j i : Nat) (a b : Bool) (k : Nat) (m : j < i) :
    parity (write j a x) i b k = parity x i b k := by
  induction k generalizing i b with
  | zero => rfl
  | succ k ih =>
    rw [parity,parity,show write j a x i = x i from ite_eq_right (by omega)]
    exact ih _ _ (by omega)

theorem invert (x : Tape) (i : Nat) (b : Bool) (k) :
    parity x i (!b) k = !(parity x i b k) := by
  induction k generalizing i b with
  | zero => rfl
  | succ k ih =>
    rw [parity,parity,show ((!b) ^^ x i) = !(b ^^ x i) by cases b <;> cases x i <;> rfl,ih]

theorem opposite {a b : Int} {v} (g : sign v a) (h : sign (!v) b) :
    a ≠ b ∧ sign v (a-b) := by
  cases v <;> simp [sign] at * <;> omega

theorem necessary (i k d) (b : Bool)
    (e : Realizes (fun x => parity x i b k) d) : k ≤ d := by
  induction k generalizing i d b with
  | zero => omega
  | succ k ih =>
    obtain ⟨p,q,r⟩ := e
    have sep (x : Tape) :
        p (write i false x) ≠ p (write i true x) ∧ sign (parity x (i+1) b k) (delta i p x) := by
      have u := r (write i false x)
      have v := r (write i true x)
      dsimp only at u v
      rw [parity,past x i (i+1) false _ k (by omega),show write i false x i = false by simp [write],
        Bool.xor_false] at u
      rw [parity,past x i (i+1) true _ k (by omega),show write i true x i = true by simp [write],
        Bool.xor_true,invert] at v
      exact opposite u v
    have a : d ≠ 0 := fun h => (sep Blank).1 (q.flat h _ _)
    have := ih (i+1) (d-1) b ⟨_,q.drop i,fun x => (sep x).2⟩
    omega

theorem exactParity (i k) (b : Bool) :
    Realizes (fun x => parity x i b k) k := by
  induction k generalizing i b with
  | zero => exact ⟨_,.const (value b),fun x => by cases b <;> simp [sign,value,parity]⟩
  | succ k ih =>
    obtain ⟨f,p,r⟩ := ih (i+1) b
    refine ⟨_,.plus p.step (.times i (.plus p.neg p.neg)),?_⟩
    intro x
    have e := r x
    dsimp only at e ⊢
    rw [parity]
    cases a : x i with
    | false => simpa [gate,a] using e
    | true =>
      simp only [Bool.xor_true,invert,gate,a,ite_true]
      cases y : parity x (i+1) b k <;> rw [y] at e <;> simp [sign] at * <;> omega

end Threshold

end
end TreeColors

/- ColorOdd.lean -/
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

/- ColorAbelian.lean -/
/-! Direct products of cyclic groups of two-power order. The comparison
allows every injective homomorphism between the actual finite products. -/
namespace TreeColors
noncomputable section
namespace Abelian

abbrev Shape := List Nat
abbrev Cyc (a : Nat) := Fin (2^a)

def space : Shape → Type
  | [] => Unit
  | a::s => Cyc a × space s
def nilAt (a : Nat) : Cyc a := ⟨0,Nat.pow_pos (by decide)⟩
def plus {a : Nat} (x y : Cyc a) : Cyc a :=
  ⟨(x.val+y.val) % 2^a,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
def origin : (s : Shape) → space s
  | [] => ()
  | a::s => (nilAt a,origin s)
def add : (s : Shape) → space s → space s → space s
  | [],_,_ => ()
  | _::s,(x,u),(y,v) => (plus x y,add s u v)

def Fits (s t : Shape) := ∃ f : space s → space t,
  f (origin s) = origin t ∧ (∀ x y, f (add s x y) = add t (f x) (f y)) ∧
  ∀ x y, f x = f y → x = y
def Small (b : Nat) (s : Shape) := (∀ a ∈ s, 0 < a) ∧ s.sum ≤ b^3
def run (n : Nat) := record Fits (fun i => Small (n+i))

end Abelian

def thirtySeventhEntry := Abelian.run thirtySixthEntry

namespace Abelian

variable {a b : Nat} {s t : Shape}

theorem zeroSum (a) : plus (nilAt a) (nilAt a) = nilAt a :=
  Fin.ext (Nat.zero_mod _)

theorem weights (h : a ≤ b) : 2^(b-a) * 2^a = 2^b := by
  rw [← Nat.pow_add,Nat.sub_add_cancel h]

def up (h : a ≤ b) (x : Cyc a) : Cyc b :=
  ⟨2^(b-a)*x.val,Nat.lt_of_lt_of_eq
    (Nat.mul_lt_mul_of_pos_left x.isLt (Nat.pow_pos (by decide))) (weights h)⟩

theorem upSum (h : a ≤ b) (x y : Cyc a) : up h (plus x y) = plus (up h x) (up h y) := by
  apply Fin.ext
  change 2^(b-a) * ((x.val+y.val) % 2^a) =
    (2^(b-a)*x.val+2^(b-a)*y.val) % 2^b
  rw [← Nat.mul_mod_mul_left,weights h,Nat.mul_add]

theorem upInj (h : a ≤ b) {x y : Cyc a} (e : up h x = up h y) : x = y :=
  Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
    (show 2^(b-a)*x.val = 2^(b-a)*y.val from congrArg Fin.val e))

theorem lift (h : Words.Fits s t) : Fits s t := by
  induction h with
  | nil => exact ⟨id,rfl,fun _ _ => rfl,fun _ _ e => e⟩
  | @drop b s t _ ih =>
    obtain ⟨f,z,g,i⟩ := ih
    refine ⟨fun x => (nilAt b,f x),?_,?_,fun _ _ e => i _ _ (congrArg Prod.snd e)⟩
    · exact Prod.ext rfl z
    intro x y
    exact Prod.ext (zeroSum b).symm (g x y)
  | @keep a b s t e _ ih =>
    obtain ⟨f,z,g,i⟩ := ih
    refine ⟨fun (x,u) => (up e x,f u),?_,?_,?_⟩
    · exact Prod.ext (Fin.ext (Nat.mul_zero _)) z
    · rintro ⟨x,u⟩ ⟨y,v⟩
      exact Prod.ext (upSum e x y) (g u v)
    rintro ⟨x,u⟩ ⟨y,v⟩ w
    exact Prod.ext (upInj e (congrArg Prod.fst w)) (i _ _ (congrArg Prod.snd w))

theorem limited {k} (h : Small k s) : Words.Small (k^3) s := by
  have e (l : List Nat) (p : ∀ a ∈ l, 0 < a) : Words.Small l.sum l := by
    induction l with
    | nil => exact ⟨Nat.le_refl _,by simp⟩
    | cons a l ih =>
      obtain ⟨m,b⟩ := List.forall_mem_cons.mp p
      obtain ⟨w,t⟩ := ih b
      simp only [Words.Small,List.length_cons,List.sum_cons,List.forall_mem_cons]
      exact ⟨by omega,by omega,fun i c => Nat.le_trans (t i c) (Nat.le_add_left ..)⟩
  obtain ⟨b,w⟩ := e s h.1
  exact ⟨Nat.le_trans b h.2,fun i m => Nat.le_trans (w i m) h.2⟩

theorem exactRun (n) : Peak (fun k => ∃ x, Avoid Fits (fun i => Small (n+i)) k x) (run n) := by
  apply recordExact
  · intro x
    obtain ⟨i,j,h,v⟩ := Embeds.higman naturalOrder x
    exact ⟨i,j,h,lift v⟩
  intro i
  obtain ⟨l,h⟩ := Words.options ((n+i)^3)
  exact ⟨l,fun _ b => h _ (limited b)⟩

end Abelian

end
end TreeColors

/- ColorTorsion.lean -/
namespace TreeColors
noncomputable section
namespace Abelian
variable {a r : Nat}
def times (a r : Nat) (x : Cyc a) : Cyc a :=
  ⟨2^r*x.val % 2^a,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
def high (h : r < a) : Cyc a :=
  ⟨2^(a-1),Nat.pow_lt_pow_right (by decide) (by omega)⟩

def Special (a r : Nat) (x : Cyc a) :=
  plus x x = nilAt a ∧ ∃ z, times a r z = x

theorem doubleSize (a : Nat) (p : 0 < a) : 2^(a-1) + 2^(a-1) = 2^a := by
  rw [← Nat.mul_two,← Nat.pow_succ,show (a-1).succ=a by omega]

theorem specialZero (a r) : Special a r (nilAt a) :=
  ⟨zeroSum _,nilAt _,Fin.ext (by simp [times,nilAt])⟩

theorem specialHigh (h : r < a) : Special a r (high h) := by
  constructor
  · apply Fin.ext
    change (2^(a-1) + 2^(a-1)) % 2^a = 0
    rw [doubleSize a (by omega),Nat.mod_self]
  let z : Cyc a := ⟨2^(a-1-r),Nat.pow_lt_pow_right (by decide) (by omega)⟩
  refine ⟨z,?_⟩
  apply Fin.ext
  change 2^r * 2^(a-1-r) % 2^a = 2^(a-1)
  rw [← Nat.pow_add,show r+(a-1-r)=a-1 by omega,Nat.mod_eq_of_lt (show 2^(a-1) < 2^a from (high h).isLt)]

theorem casesSpecial {x : Cyc a} (q : Special a r x) :
    x = nilAt a ∨ ∃ h : r < a, x = high h := by
  have m : (x.val+x.val) % 2^a = 0 := congrArg Fin.val q.1
  by_cases b : x.val+x.val < 2^a
  · rw [Nat.mod_eq_of_lt b] at m
    exact .inl (Fin.ext (show x.val = 0 by omega))
  by_cases y : r < a
  · have t := x.isLt
    have u := doubleSize a (by omega)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at m
    exact .inr ⟨y,Fin.ext (show x.val = 2^(a-1) by omega)⟩
  obtain ⟨z,e⟩ := q.2
  exact .inl (e.symm.trans (Fin.ext (Nat.mod_eq_zero_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (Nat.le_of_not_gt y)) _))))

theorem next (a r : Nat) (x : Cyc a) :
    times a (r+1) x = plus (times a r x) (times a r x) := by
  apply Fin.ext
  change 2^(r+1) * x.val % 2^a = (2^r*x.val%2^a+2^r*x.val%2^a)%2^a
  rw [← Nat.add_mod,Nat.pow_succ,Nat.mul_two,Nat.add_mul]

def scale : (s : Shape) → Nat → space s → space s
  | [],_,_ => ()
  | a::s,r,(x,u) => (times a r x, scale s r u)
def Torsion (s : Shape) (r : Nat) (x : space s) :=
  add s x x = origin s ∧ ∃ y, scale s r y = x

theorem split (a s r x y) :
    Torsion (a::s) r (x,y) ↔ Special a r x ∧ Torsion s r y := by
  constructor
  · rintro ⟨e,⟨b,z⟩,t⟩
    exact ⟨⟨congrArg Prod.fst e,b,congrArg Prod.fst t⟩,
      congrArg Prod.snd e,z,congrArg Prod.snd t⟩
  rintro ⟨⟨u,b,e⟩,v,z,t⟩
  exact ⟨Prod.ext u v,(b,z),Prod.ext e t⟩

theorem base (s) (x : space s) : scale s 0 x = x := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨x,y⟩ := x
    exact Prod.ext (Fin.ext (show 2^0*x.val % 2^a = x.val by
      rw [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt x.isLt])) (ih y)

theorem step (s r) (x : space s) :
    scale s (r+1) x = add s (scale s r x) (scale s r x) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨x,y⟩ := x
    exact Prod.ext (next a r x) (ih y)

theorem preserve {s t} {f : space s → space t} (z : f (origin s) = origin t)
    (h : ∀ x y, f (add s x y) = add t (f x) (f y)) {x} (u : Torsion s r x) :
    Torsion t r (f x) := by
  obtain ⟨a,y,e⟩ := u
  refine ⟨by rw [← h,a,z],f y,?_⟩
  rw [← e]
  clear e
  induction r with
  | zero => rw [base,base]
  | succ r ih => rw [step,step,ih,← h]

end Abelian

end
end TreeColors

/- ColorRoots.lean -/
namespace TreeColors
noncomputable section
namespace Abelian

def rank (r : Nat) : Shape → Nat
  | [] => 0
  | a::s => if r < a then rank r s + 1 else rank r s

def roots : (s : Shape) → Nat → List (space s)
  | [],_ => [()]
  | a::s,r =>
    let l := roots s r
    let z := l.map (Prod.mk (nilAt a))
    if h : r < a then z ++ l.map (Prod.mk (high h)) else z

theorem number (s r) : (roots s r).length = 2^rank r s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (if h : r < a then (roots s r).map (Prod.mk (nilAt a)) ++ (roots s r).map (Prod.mk (high h))
      else (roots s r).map (Prod.mk (nilAt a))).length = _
    by_cases h : r < a
    · simp [rank,h,ih,Nat.pow_succ,Nat.mul_two]
    simp [rank,h,ih]

theorem uniqueMap {A B : Type} (l : List A) (f : A → B) (u : ∀ a b, f a = f b → a = b)
    (d : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (d.imp (fun a e => a (u _ _ e)))

theorem distinct (s r) : (roots s r).Nodup := by
  induction s with
  | nil => exact (show [()].Nodup by simp)
  | cons a s ih =>
    have t (x : Cyc a) : ((roots s r).map (Prod.mk x)).Nodup :=
      uniqueMap _ _ (fun _ _ e => congrArg Prod.snd e) ih
    change (if h : r < a then (roots s r).map (Prod.mk (nilAt a)) ++ (roots s r).map (Prod.mk (high h))
      else (roots s r).map (Prod.mk (nilAt a))).Nodup
    split
    · rename_i h
      refine List.nodup_append.mpr ⟨t _,t _,?_⟩
      intro x m y b e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      have u : 0 = 2^(a-1) := congrArg Fin.val (congrArg Prod.fst e)
      exact Nat.ne_of_lt (Nat.pow_pos (by decide)) u
    exact t _

theorem enumerates (s r) (x : space s) : x ∈ roots s r ↔ Torsion s r x := by
  induction s with
  | nil => exact ⟨fun _ => ⟨rfl,(),rfl⟩,fun _ => List.mem_cons_self⟩
  | cons a s ih =>
    obtain ⟨x,y⟩ := x
    rw [split]
    change (x,y) ∈ (if h : r < a then (roots s r).map (Prod.mk (nilAt a)) ++ (roots s r).map (Prod.mk (high h))
      else (roots s r).map (Prod.mk (nilAt a))) ↔ _
    constructor
    · intro b
      split at b
      · rename_i h
        rcases List.mem_append.mp b with m|m
        · obtain ⟨u,q,e⟩ := List.mem_map.mp m
          cases e
          exact ⟨specialZero ..,(ih _).mp q⟩
        obtain ⟨u,q,e⟩ := List.mem_map.mp m
        cases e
        exact ⟨specialHigh h,(ih _).mp q⟩
      obtain ⟨u,q,e⟩ := List.mem_map.mp b
      cases e
      exact ⟨specialZero ..,(ih _).mp q⟩
    rintro ⟨b,t⟩
    have q := (ih _).mpr t
    rcases casesSpecial b with rfl|⟨h,rfl⟩
    · have m : (nilAt a,y) ∈ (roots s r).map (Prod.mk (nilAt a)) := List.mem_map.mpr ⟨y,q,rfl⟩
      split
      · exact List.mem_append_left _ m
      exact m
    rw [dite_eq_left h]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨y,q,rfl⟩)

theorem obstruct {s t} (m : Fits s t) (r : Nat) : rank r s ≤ rank r t := by
  obtain ⟨f,z,g,k⟩ := m
  have l : (roots s r).map f ⊆ roots t r := by
    intro i b
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp b
    exact (enumerates ..).mpr (preserve z g ((enumerates ..).mp h))
  have u := (uniqueMap _ _ k (distinct s r)).length_le_of_subset l
  rw [List.length_map,number,number] at u
  exact (Nat.pow_le_pow_iff_right (by decide)).mp u

end Abelian

end
end TreeColors

/- ColorTorsionPlay.lean -/
namespace TreeColors
noncomputable section
namespace Abelian
open Vectors

def Budget (d t : Nat) (s : Shape) :=
  (∀ a ∈ s, 0 < a ∧ a ≤ d) ∧ s.sum ≤ d*d*t

def Better (d : Nat) (s t : Shape) := ∃ r, r < d ∧ rank r t < rank r s
def Game (d n m : Nat) :=
  ∃ x : Nat → Shape, (∀ t, n ≤ t → t < m → Budget d t (x t)) ∧
    ∀ a b, n ≤ a → a < b → b < m → Better d (x a) (x b)

def batch (d k : Nat) (s : Shape) := List.replicate k (d+1) ++ s

theorem cap {d t s k} (u : Budget d t s) (a : k ≤ t) :
    Budget (d+1) t (batch d k s) := by
  constructor
  · intro i h
    rcases List.mem_append.mp h with e|e
    · rw [(List.mem_replicate.mp e).2];omega
    exact ⟨(u.1 _ e).1,Nat.le_succ_of_le (u.1 _ e).2⟩
  have val (j) : (batch d j s).sum = (d+1)*j + s.sum := by
    induction j with
    | zero => simp [batch]
    | succ j ih =>
      rw [show batch d (j+1) s = (d+1) :: batch d j s by simp [batch,List.replicate_succ],
        List.sum_cons,ih,Nat.mul_succ]
      omega
  rw [val]
  have c := Nat.add_le_add (Nat.mul_le_mul_left (d+1) a) u.2
  have b : (d+1)*t+d*d*t ≤ (d+1)*(d+1)*t := by
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  exact Nat.le_trans c b

theorem emptyRank {d t s} (h : Budget d t s) : rank d s = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨y,b⟩ := List.forall_mem_cons.mp h.1
    have e := Nat.le_trans (Nat.le_add_left s.sum a)
      (show a+s.sum ≤ d*d*t by rw [← List.sum_cons]; exact h.2)
    rw [rank,ite_eq_right (by omega),ih ⟨b,e⟩]

theorem moreRank (d k s r) (l : r ≤ d) : rank r (batch d k s) = rank r s + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show batch d (k+1) s = (d+1) :: batch d k s by simp [batch,List.replicate_succ],
      rank,ite_eq_left (by omega),ih,Nat.add_assoc]

theorem play {d} (p : ∀ n, Game d n (finish d n)) (k n) (h : k ≤ n+1) :
    let m := repeatOp (finish d) k n
    ∃ x : Nat → Shape, (∀ t, n ≤ t → t < m → Budget (d+1) t (x t) ∧ rank d (x t) < k) ∧
      ∀ a b, n ≤ a → a < b → b < m → Better (d+1) (x a) (x b) := by
  induction k generalizing n with
  | zero =>
    exact ⟨fun _ => [],fun _ l g => False.elim ((Nat.not_lt_of_ge l) g),
      fun _ _ l t v => False.elim (Nat.not_lt_of_ge (Nat.le_trans l (Nat.le_of_lt t)) v)⟩
  | succ k ih =>
    rw [turn]
    let m := finish d n
    have z : n < m := further d n
    obtain ⟨x,c,u⟩ := p n
    obtain ⟨y,e,v⟩ := ih m (by omega)
    let f := fun i => if i < m then batch d k (x i) else y i
    have score (i) (a : n ≤ i) (b : i < m) : rank d (f i) = k := by
      unfold f
      rw [ite_eq_left b,moreRank _ _ _ d (Nat.le_refl _),emptyRank (c _ a b),Nat.zero_add]
    refine ⟨f,?_,?_⟩
    · intro t a b
      by_cases g : t < m
      · refine ⟨?_,by rw [score t a g];omega⟩
        unfold f;rw [ite_eq_left g]
        exact cap (c t a g) (by omega)
      unfold f;rw [ite_eq_right g]
      obtain ⟨x,y⟩ := e t (by omega) b
      exact ⟨x,Nat.lt_succ_of_lt y⟩
    intro a b l r m'
    by_cases q : b < m
    · obtain ⟨j,w,h⟩ := u a b l r q
      refine ⟨j,by omega,?_⟩
      unfold f
      rw [ite_eq_left q,ite_eq_left (by omega),moreRank _ _ _ _ (by omega),
        moreRank _ _ _ _ (by omega)]
      omega
    by_cases j : a < m
    · refine ⟨d,Nat.lt_succ_self _,?_⟩
      rw [score a l j]
      unfold f;rw [ite_eq_right q]
      exact (e b (by omega) m').2
    unfold f
    rw [ite_eq_right q,ite_eq_right j]
    exact v a b (by omega) r m'

theorem strategy (d n : Nat) : Game d n (finish d n) := by
  induction d generalizing n with
  | zero =>
    change Game 0 n (n+1)
    exact ⟨fun _ => [],fun _ _ _ => by simp [Budget],fun _ _ _ _ _ => by omega⟩
  | succ d ih =>
    obtain ⟨x,b,u⟩ := play ih (n+1) n (Nat.le_refl _)
    rw [finish]
    exact ⟨x,fun _ l r => (b _ l r).1,u⟩

theorem length (n : Nat) : finish n n - n ≤ run n := by
  obtain ⟨x,b,u⟩ := strategy n n
  apply (exactRun n).2
  refine ⟨fun i => x (n+i),?_,?_⟩
  · intro i h
    obtain ⟨y,v⟩ := b (n+i) (by omega) (by omega)
    have e : n ≤ n+i := by omega
    refine ⟨fun _ l => (y _ l).1,Nat.le_trans v ?_⟩
    rw [show (n+i)^3 = (n+i)*(n+i)*(n+i) by rw [Nat.pow_succ,Nat.pow_two]]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul e e)
  intro i j a t g
  obtain ⟨r,_,e⟩ := u (n+i) (n+j) (by omega) (by omega) (by omega)
  exact Nat.not_lt_of_ge (obstruct g r) e

theorem lower {n} (l : 4 ≤ n) : PlotScale.unit n < run n := by
  have e := Reactor.payoff l
  have v := length n
  omega

end Abelian

theorem thirtySixthLarge : 256 ≤ thirtySixthEntry :=
  Nat.le_trans thirtyFifthLarge (Nat.le_of_lt thirtySixthWins)

namespace PlotScale
theorem thirtySeventhJump : unit thirtySixthEntry < thirtySeventhEntry :=
  Abelian.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtySixthLarge)
end PlotScale

theorem thirtySeventhWins : thirtySixthEntry < thirtySeventhEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtySixthLarge)) PlotScale.thirtySeventhJump

end
end TreeColors

/- ColorDyadic.lean -/
namespace TreeColors
noncomputable section
namespace Dyadic

/-- The schedule belongs to one fixed binary expansion, common to all precisions. -/
def start : Nat → Nat
  | 0 => 0
  | r+1 => start r + Cells.ack (2*(r+4)) (r+4)

def phase (i : Nat) := peak (fun r => start r ≤ i)

def den : Nat → Nat
  | 0 => 16
  | i+1 => den i ^ (phase i + 3)

def stride (i : Nat) := den i ^ (phase i + 2)

def num : Nat → Nat
  | 0 => 1
  | i+1 => num i * stride i + 1

/-- At this depth the entire interval lies within distance q^(-n-1) of p/q. -/
def Inside (n p q i : Nat) :=
  p * den i * q^n < num i * q * q^n + den i ∧
  (num i+1) * q * q^n < p * den i * q^n + den i

def Good (n q : Nat) := 2 ≤ q ∧ ∃ p i, Inside n p q i

def least (n : Nat) := minimum (Good n)

end Dyadic

def thirtyEighthEntry := Dyadic.least thirtySeventhEntry

namespace Dyadic

theorem startGE (r) : r ≤ start r := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r h =>
    rw [start]
    have := (Cells.ackFacts (2*(r+4))).2 (r+4)
    omega

theorem starts : Increases start := by
  apply increasesOfStep
  intro r
  rw [start]
  have := (Cells.ackFacts (2*(r+4))).2 (r+4)
  omega

theorem current (i : Nat) : Peak (fun r => start r ≤ i) (phase i) :=
  hasPeak (b:=i) (fun r h => Nat.le_trans (startGE r) h) ⟨0,Nat.zero_le _⟩

theorem split (i : Nat) : den (i+1) = den i * stride i := by
  rw [den, stride, Nat.pow_succ, Nat.mul_comm]

theorem growth (i : Nat) : i + 16 ≤ den i ∧ 4 * den i ≤ stride i := by
  have b (k) (u : k + 16 ≤ den k) : 4 * den k ≤ stride k := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega : 0 < den k)
      (show 2 ≤ phase k + 2 by omega))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  suffices ∀ k, k+16 ≤ den k from ⟨this i,b i (this i)⟩
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [split]
    have t := b k ih
    have h := Nat.le_mul_of_pos_left (stride k) (by omega : 0 < den k)
    omega

theorem reduced (i : Nat) : Nat.Coprime (den i) (num i) := by
  cases i with
  | zero => change Nat.Coprime 16 1;decide
  | succ i =>
    have h : Nat.Coprime (stride i) (num (i+1)) := by
      rw [Nat.coprime_iff_gcd_eq_one,num,Nat.add_comm,Nat.gcd_add_mul_right_right,Nat.gcd_one_right]
    have e : den i ∣ stride i := by
      rw [stride,Nat.pow_succ]
      exact Nat.dvd_mul_left ..
    rw [den]
    exact (Nat.Coprime.coprime_dvd_left e h).pow_left _

end Dyadic

end
end TreeColors

/- ColorInterval.lean -/
namespace TreeColors
noncomputable section
namespace Dyadic

theorem inner {n p q i} (h : Inside n p q i) : Inside n p q (i+1) := by
  have u := growth i
  have pos : 0 < stride i := by omega
  have a := Nat.mul_lt_mul_of_pos_right h.1 pos
  have b := Nat.mul_lt_mul_of_pos_right h.2 pos
  have t := Nat.mul_le_mul_right (q*q^n) (by omega : 2 ≤ stride i)
  unfold Inside
  rw [split,num]
  constructor <;> grind

theorem nested {n p q i j} (h : Inside n p q i) (l : i ≤ j) : Inside n p q j := by
  induction l with
  | refl => exact h
  | step _ ih => exact inner ih

theorem witness {n i} (h : n ≤ phase i) : Inside n (num i) (den i) (i+1) := by
  have a := (growth i).1
  have e : 2 * (den i * den i^n) < den (i+1) := by
    rw [den]
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega : 0 < den i)
      (by omega : n+2 ≤ phase i + 3))
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm 2,Nat.mul_comm (den i) (den i^n)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos
      (Nat.pow_pos (by omega)) (by omega))
  unfold Inside
  rw [split] at e
  rw [split,num]
  constructor <;> grind

theorem attained (n) : Good n (least n) ∧ ∀ q, Good n q → least n ≤ q := by
  apply minimumSpec
  have x := (growth (start n)).1
  exact ⟨den (start n),by omega,num (start n),_,witness ((current _).2 n (Nat.le_refl _))⟩

def Miss (n p q i : Nat) :=
  p * den i * q^n + den i ≤ num i * q * q^n ∨
  (num i+1) * q * q^n + den i ≤ p * den i * q^n

theorem misses {n p q i} (h : Miss n p q i) : Miss n p q (i+1) := by
  have u := growth i
  have t := Nat.mul_le_mul_right (q*q^n) (by omega : 2 ≤ stride i)
  unfold Miss
  rw [split,num]
  rcases h with a|a
  · have := Nat.mul_le_mul_right (stride i) a
    left; grind
  · have := Nat.mul_le_mul_right (stride i) a
    right; grind

theorem incompatible {n p q i j} (h : Miss n p q i) (l : Inside n p q j) : False := by
  have a := nested l (Nat.le_max_right i j)
  have v (k) (r : i ≤ k) : Miss n p q k := by
    induction r with
    | refl => exact h
    | step _ ih => exact misses ih
  have u := v _ (Nat.le_max_left i j)
  unfold Miss at u
  unfold Inside at a
  grind

theorem separates {n p q i : Nat} (a : 2 ≤ q) (b : q < den i)
    (c : 2 * den i ≤ q^n) : Miss n p q (i+1) := by
  have e : num i*q ≠ p*den i := by
    intro v
    have d := (reduced i).dvd_of_dvd_mul_left (v ▸ Nat.dvd_mul_left _ _ : den i ∣ num i * q)
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) d) b
  have u := (growth i).2
  have f := Nat.mul_le_mul_right (q^n) (by omega : 4*q ≤ stride i)
  have g := Nat.mul_le_mul_right (stride i) c
  unfold Miss
  rw [split,num]
  rcases Nat.lt_or_gt_of_ne e with t|t
  · right
    have v := Nat.mul_le_mul_right (stride i * q^n) (show num i*q+1 ≤ p*den i from t)
    grind
  · left
    have v := Nat.mul_le_mul_right (stride i * q^n) (show p*den i+1 ≤ num i*q from t)
    grind

end Dyadic

end
end TreeColors

/- ColorDenominator.lean -/
namespace TreeColors
noncomputable section
namespace Dyadic

theorem firstCrossing {n q} (h : 5 ≤ n) (g : Good n q) :
    ∃ i, den i ≤ q ∧ n-3 ≤ phase i := by
  obtain ⟨a,p,j,t⟩ := g
  obtain ⟨i,b,u⟩ := naturalsLeast (fun k => q < den k)
    ⟨q,by have := (growth q).1; omega⟩
  have c : q^n < 2 * den i := Nat.lt_of_not_ge (fun r =>
    incompatible (separates a b r) t)
  cases i with
  | zero =>
    have s := Nat.le_trans (Nat.pow_le_pow_left a 5)
      (Nat.pow_le_pow_right (by omega : 0 < q) h)
    change _ < 2*16 at c
    omega
  | succ i =>
    have l : den i ≤ q := Nat.le_of_not_lt (fun k => Nat.not_succ_le_self i (u i k))
    refine ⟨i,l,?_⟩
    apply Nat.le_of_not_gt
    intro z
    apply Nat.not_le_of_gt c
    rw [den,Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left l _) a)
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem delay {n q} (h : 5 ≤ n) (g : Good n q) :
    Cells.ack (2*n) n + 16 ≤ q := by
  obtain ⟨i,e,v⟩ := firstCrossing h g
  have s := Nat.le_trans (Ramsey.weak starts v) (current i).1
  rw [show n-3 = (n-4)+1 by omega,start, show n-4+4 = n by omega] at s
  have := (growth i).1
  omega

theorem lower {n} (h : 5 ≤ n) : PlotScale.unit n < least n := by
  have v := delay h (attained n).1
  have w := Cells.fast n n
  have t := Reactor.payoff (by omega : 4 ≤ n)
  omega

end Dyadic

theorem thirtySeventhLarge : 256 ≤ thirtySeventhEntry :=
  Nat.le_trans thirtySixthLarge (Nat.le_of_lt thirtySeventhWins)

namespace PlotScale
theorem thirtyEighthJump : unit thirtySeventhEntry < thirtyEighthEntry :=
  Dyadic.lower (Nat.le_trans (by decide : 5 ≤ 256) thirtySeventhLarge)
end PlotScale

theorem thirtyEighthWins : thirtySeventhEntry < thirtyEighthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtySeventhLarge)) PlotScale.thirtyEighthJump

end
end TreeColors

/- ColorRefine.lean -/
namespace TreeColors
noncomputable section
namespace Dyadic

theorem refines {n p q i : Nat} (a : 2 ≤ q) (b : q*q^n < den i) :
    Inside n p q (i+1) ∨ Miss n p q (i+1) := by
  have c := (growth i).2
  have d := Nat.mul_pos (by omega : 0 < q) (Nat.pow_pos (n:=n) (by omega : 0 < q))
  by_cases m : p*den i*q^n + den i ≤ num i*q*q^n
  · right
    unfold Miss
    rw [split,num]
    have := Nat.mul_le_mul_right (stride i) m
    left; grind
  have u := Nat.mul_le_mul_right (stride i)
    (Nat.succ_le_of_lt (Nat.lt_of_not_ge m))
  by_cases l : p*den i*q^n ≤ num i*q*q^n + den i
  · left
    have := Nat.mul_le_mul_right (stride i) l
    unfold Inside
    rw [split,num]
    constructor <;> grind
  have := Nat.mul_le_mul_right (stride i)
    (Nat.succ_le_of_lt (Nat.lt_of_not_ge l))
  right
  unfold Miss
  rw [split,num]
  right; grind

theorem small (i) : num i+1 ≤ den i := by
  induction i with
  | zero => change 1+1 ≤ 16;decide
  | succ i ih =>
    have u := growth i
    have := Nat.mul_le_mul_right (stride i) ih
    rw [split,num]
    grind

theorem test {n q} (a : 2 ≤ q) :
    Good n q ↔ ∃ p ≤ q, Inside n p q (q*q^n+1) := by
  constructor
  · rintro ⟨_,p,j,h⟩
    have u : p ≤ q := by
      apply Nat.le_of_not_gt
      intro k
      have w := Nat.mul_le_mul_right (den j*q^n) (Nat.succ_le_of_lt k)
      have x := Nat.mul_le_mul_right (q*q^n) (small j)
      have y := Nat.le_mul_of_pos_right (den j) (Nat.pow_pos (n:=n) (by omega : 0 < q))
      unfold Inside at h
      grind
    have t := (growth (q*q^n)).1
    exact ⟨p,u,(refines (n:=n) (p:=p) (i:=q*q^n) a (by omega)).resolve_right
      (fun z => incompatible z h)⟩
  rintro ⟨p,_,v⟩
  exact ⟨a,p,_,v⟩

end Dyadic

end
end TreeColors

/- ColorSeries.lean -/
namespace TreeColors
noncomputable section
namespace Series

/-- Exponents of the nonzero terms of F. -/
def mark : Nat → Nat
  | 0 => 1
  | i+1 => Vectors.finish (i+1) ((i+2)*mark i)

/-- Coefficient of X^k in F^d, counted as ordered choices. -/
def ways : Nat → Rate
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => fun k => ((List.range (k+1)).map fun i =>
      if mark i ≤ k then ways d (k-mark i) else 0).sum

abbrev Term := Nat × Nat

def part (m : Term) (k : Nat) :=
  if m.1 ≤ k then ways m.2 (k-m.1) else 0

def coeff (p : List Term) (c : Term → Int) (k : Nat) :=
  (p.map fun m => c m * (part m k : Int)).sum

def Fits (n : Nat) (p : List Term) (c : Term → Int) :=
  p.Nodup ∧ p.length ≤ n+1 ∧ (∃ m ∈ p, m.1 = 0) ∧
  ∀ m ∈ p, m.2 ≤ n ∧ c m ≠ 0

def Silent (n t : Nat) :=
  ∃ p c, Fits n p c ∧ ∀ k < t, coeff p c k = 0

def order (n) := peak (Silent n)

end Series

def thirtyNinthEntry := Series.order thirtyEighthEntry

namespace Series

theorem gaps (i) : (i+2)*mark i < mark (i+1) := Vectors.further _ _

theorem growing : Increases mark := by
  apply increasesOfStep
  exact fun i => Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) (gaps i)

theorem index (i) : i < mark i := by
  induction i with
  | zero => exact Nat.lt_succ_self _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (growing (Nat.lt_succ_self i))

theorem zeroList {A B : Type} [Add B] [OfNat B 0] (z : (0:B)+0 = 0)
    (f : A → B) (l : List A) (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,h a List.mem_cons_self,
      ih (fun x e => h x (List.mem_cons_of_mem _ e)),z]

theorem single {A B : Type} [Add B] [OfNat B 0] (z : ∀ b : B, 0+b=b) (w : ∀ b : B, b+0=b)
    (f : A → B) (l : List A) (a : A) (u : l.Nodup) (v : a ∈ l)
    (h : ∀ x ∈ l, x ≠ a → f x = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨e,t⟩ := List.nodup_cons.mp u
    rw [List.map_cons,List.sum_cons]
    by_cases g : b = a
    · subst b
      rw [zeroList (z 0) f l (fun x k => h x (List.mem_cons_of_mem _ k)
        (by intro r;subst x;exact e k)),w]
    · rw [h b List.mem_cons_self g,z]
      exact ih t ((List.mem_cons.mp v).resolve_left (Ne.symm g))
        (fun x k => h x (List.mem_cons_of_mem _ k))

theorem noWays {i d k} (a : d * mark i < k) (b : k < mark (i+1)) :
    ways d k = 0 := by
  induction d generalizing k with
  | zero => simp only [ways,ite_eq_right (by omega : k ≠ 0)]
  | succ d ih =>
    simp only [ways]
    apply zeroList (Nat.zero_add _)
    intro r _
    by_cases u : mark r ≤ k
    · rw [ite_eq_left u]
      have l : r ≤ i := Nat.le_of_not_gt (fun t =>
        Nat.not_le_of_gt (Nat.lt_of_le_of_lt u b) (Ramsey.weak growing t))
      have e := Ramsey.weak growing l
      rw [Nat.succ_mul] at a
      exact ih (by omega) (by omega)
    rw [ite_eq_right u]

theorem leading {i d} (e : d * mark i < mark (i+1)) : ways d (d * mark i) = 1 := by
  induction d with
  | zero => simp [ways]
  | succ d ih =>
    rw [Nat.succ_mul] at *
    have v := index i
    simp only [ways]
    rw [single Nat.zero_add Nat.add_zero _ _ i List.nodup_range
      (List.mem_range.mpr (by omega))]
    · simp [ih (by omega)]
    intro x _ p
    by_cases u : mark x ≤ d*mark i + mark i
    · rw [ite_eq_left u]
      have l : x < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt (fun t =>
        Nat.not_le_of_gt (Nat.lt_of_le_of_lt u e) (Ramsey.weak growing t))) p
      have t := growing l
      exact noWays (i:=i) (by omega) (by omega)
    rw [ite_eq_right u]

end Series

end
end TreeColors

/- ColorBand.lean -/
namespace TreeColors
noncomputable section
namespace Series

def band (t : Nat) := peak (fun i => mark i ≤ t)

theorem inBand {i x} (a : mark i ≤ x) (b : x < mark (i+1)) : band x = i := by
  obtain ⟨u,v⟩ := hasPeak (P:=fun r => mark r ≤ x) (b:=x)
    (fun r h => Nat.le_trans (Nat.le_of_lt (index r)) h) ⟨_,a⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun t =>
    Nat.not_le_of_gt b (Nat.le_trans (Ramsey.weak growing t) u))) (v _ a)

theorem empty {n p c} (f : Fits n p c) :
    ∃ i, n ≤ i ∧ i ≤ 2*n+1 ∧ ∀ m ∈ p, m.1 < mark i ∨ mark (i+1) ≤ m.1 := by
  apply Classical.byContradiction
  intro h
  have cover : List.range (n+2) ⊆ p.map (fun m => band m.1 - n) := by
    intro r u
    have e := List.mem_range.mp u
    apply List.mem_map.mpr
    apply Classical.byContradiction
    intro w
    apply h
    refine ⟨n+r,by omega,by omega,?_⟩
    intro m t
    by_cases k : mark (n+r) ≤ m.1
    · right
      apply Nat.le_of_not_gt
      intro l
      exact w ⟨m,t,by rw [inBand k l];omega⟩
    exact .inl (by omega)
  have d := List.nodup_range.length_le_of_subset cover
  rw [List.length_range,List.length_map] at d
  have := f.2.1
  omega

def top (i : Nat) (m : Term) := m.2 * mark i + m.1

theorem distinct {x y : Term} {i} (a : x.1 < mark i) (b : y.1 < mark i)
    (e : top i x = top i y) : x = y := by
  unfold top at e
  have t : x.2 = y.2 := by
    rcases Nat.lt_trichotomy x.2 y.2 with l|l|l
    · have v := Nat.mul_le_mul_right (mark i) (Nat.succ_le_of_lt l)
      rw [Nat.succ_mul] at v; omega
    · exact l
    have v := Nat.mul_le_mul_right (mark i) (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at v; omega
  rw [t] at e
  exact Prod.ext (by omega) t

theorem maximum {n p c} (f : Fits n p c) {i} (l : n ≤ i) :
    ∃ m ∈ p, m.1 < mark i ∧ top i m < mark (i+1) ∧
      ∀ x ∈ p, x.1 < mark i → top i x ≤ top i m := by
  let P := fun d => ∃ m ∈ p, m.1 < mark i ∧ top i m = d
  have b (d) (u : P d) : d < mark (i+1) := by
    obtain ⟨m,t,a,rfl⟩ := u
    have h := (f.2.2.2 m t).1
    have v := Nat.mul_le_mul_right (mark i) (by omega : m.2+1 ≤ i+2)
    rw [Nat.succ_mul] at v
    have k := gaps i
    unfold top
    omega
  obtain ⟨m,t,r⟩ := f.2.2.1
  have j := index i
  obtain ⟨⟨y,g,w,e⟩,z⟩ := hasPeak (P:=P) (fun _ h => Nat.le_of_lt (b _ h))
    ⟨_,m,t,by omega,rfl⟩
  exact ⟨y,g,w,b _ ⟨y,g,w,rfl⟩,fun x u v => e.symm ▸ z _ ⟨x,u,v,rfl⟩⟩

theorem detects {n p c} (f : Fits n p c) :
    ∃ k < mark (2*n+2), coeff p c k ≠ 0 := by
  obtain ⟨i,l,b,g⟩ := empty f
  obtain ⟨m,u,v,e,z⟩ := maximum f l
  refine ⟨top i m,Nat.lt_of_lt_of_le e (Ramsey.weak growing (by omega)),?_⟩
  unfold coeff
  rw [single Int.zero_add Int.add_zero _ _ m f.1 u]
  · have t : part m (top i m) = 1 := by
      unfold part top
      unfold top at e
      rw [ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel,leading (i:=i) (by omega)]
    simpa [t] using (f.2.2.2 m u).2
  intro x r h
  suffices part x (top i m) = 0 by simp [this]
  unfold part
  by_cases a : x.1 ≤ top i m
  · rw [ite_eq_left a]
    have w := (g x r).resolve_right (by omega)
    have k := Nat.lt_of_le_of_ne (z x r w) (fun t => h (distinct w v t))
    unfold top at k
    exact noWays (i:=i) (by unfold top;omega) (by omega)
  rw [ite_eq_right a]

theorem ceiling {n t} (h : Silent n t) : t < mark (2*n+2) := by
  obtain ⟨p,c,b,u⟩ := h
  obtain ⟨k,l,a⟩ := detects b
  exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt (fun e => a (u k e))) l

end Series

end
end TreeColors

/- ColorCancellation.lean -/
namespace TreeColors
noncomputable section
namespace Series

def lows : Nat → List Term
  | 0 => []
  | n+1 => (mark n,0) :: lows n

def signed (m : Term) : Int := if m.2 = 0 then -1 else 1

theorem lowMem {m : Term} {n} : m ∈ lows n ↔ ∃ i < n, m = (mark i,0) := by
  induction n with
  | zero => simp [lows]
  | succ n ih =>
    rw [lows,List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,t,h⟩)
      · exact ⟨n,by omega,e⟩
      · exact ⟨i,by omega,h⟩
    rintro ⟨i,t,h⟩
    by_cases e : i = n
    · exact .inl (e ▸ h)
    exact .inr ⟨i,by omega,h⟩

theorem lowShape (n) : (lows n).Nodup ∧ (lows n).length = n := by
  induction n with
  | zero => simp [lows]
  | succ n ih =>
    rw [lows,List.nodup_cons,List.length_cons,ih.2]
    refine ⟨⟨?_,ih.1⟩,rfl⟩
    intro u
    obtain ⟨i,t,e⟩ := lowMem.mp u
    exact Nat.ne_of_lt (growing t) (congrArg Prod.fst e.symm)

theorem valid {n} (h : 1 ≤ n) : Fits n ((0,1)::lows n) signed := by
  refine ⟨List.nodup_cons.mpr ⟨?_,(lowShape n).1⟩,
    by simp only [List.length_cons,(lowShape n).2,Nat.le_refl],⟨_,List.mem_cons_self,rfl⟩,?_⟩
  · intro e
    obtain ⟨i,_,t⟩ := lowMem.mp e
    have : (1:Nat)=0 := congrArg Prod.snd t
    omega
  intro m u
  rcases List.mem_cons.mp u with rfl|e
  · exact ⟨h,by decide⟩
  obtain ⟨i,_,rfl⟩ := lowMem.mp e
  exact ⟨Nat.zero_le _,by simp [signed]⟩

theorem pure {k i} : part (mark i,0) k = if mark i = k then 1 else 0 := by
  simp only [part,ways]
  split <;> split <;> first | rfl | omega | (split <;> omega)

theorem absent {k} (h : ∀ i, mark i ≠ k) : ways 1 k = 0 := by
  simp only [ways]
  apply zeroList (Nat.zero_add _)
  intro x _
  have := h x
  split <;> first | rfl | (split <;> omega)

theorem exampleOrder {n} (h : 1 ≤ n) : Silent n (mark n) := by
  refine ⟨_,_,valid h,?_⟩
  intro k b
  simp only [coeff, List.map_cons,List.sum_cons]
  have u : signed (0,1) * (part (0,1) k : Int) = (ways 1 k : Int) := by simp [signed,part]
  rw [u]
  by_cases v : ∃ i, mark i = k
  · obtain ⟨i,rfl⟩ := v
    have t : i < n := Nat.lt_of_not_ge (fun z => Nat.not_le_of_gt b (Ramsey.weak growing z))
    have a : ways 1 (mark i) = 1 := by
      simpa using leading (i:=i) (d:=1) (by simpa using growing (Nat.lt_succ_self i))
    rw [a,single Int.zero_add Int.add_zero _ _ (mark i,0) (lowShape n).1
      (lowMem.mpr ⟨i,t,rfl⟩)]
    · simp [pure,signed]
    intro m e r
    obtain ⟨j,_,rfl⟩ := lowMem.mp e
    have d : mark j ≠ mark i := fun l => r (congrArg (fun b => (b,0)) l)
    simp [pure,d]
  have z (i) : mark i ≠ k := fun l => v ⟨i,l⟩
  rw [absent z,zeroList (Int.zero_add _)]
  · rfl
  intro m l
  obtain ⟨i,_,rfl⟩ := lowMem.mp l
  simp [pure,z i]

theorem strongest {n} (h : 1 ≤ n) : Peak (Silent n) (order n) :=
  hasPeak (fun _ t => Nat.le_of_lt (ceiling t)) ⟨_,exampleOrder h⟩

theorem climbs (d) : Increases (Vectors.finish d) := by
  induction d with
  | zero => exact fun _ _ a => Nat.succ_lt_succ a
  | succ d ih =>
    apply increasesOfStep
    intro k
    have v (j) : repeatOp (Vectors.finish d) j k ≤ repeatOp (Vectors.finish d) j (k+1) := by
      induction j with
      | zero => exact Nat.le_succ k
      | succ j s => exact Ramsey.weak ih s
    rw [Vectors.finish]
    exact Nat.lt_of_le_of_lt (v _) (Vectors.further _ _)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < order n := by
  apply Nat.lt_of_lt_of_le _ ((strongest (by omega : 1 ≤ n)).2 _ (exampleOrder (by omega)))
  cases n with
  | zero => omega
  | succ n =>
    rw [mark]
    have a := index n
    have e := Nat.le_mul_of_pos_right (n+2) (by omega : 0 < mark n)
    have v := Reactor.payoff h
    exact Nat.lt_of_lt_of_le (by omega : PlotScale.unit (n+1) < Vectors.finish (n+1) (n+1))
      (Ramsey.weak (climbs (n+1)) (by omega))

end Series

theorem thirtyEighthLarge : 256 ≤ thirtyEighthEntry :=
  Nat.le_trans thirtySeventhLarge (Nat.le_of_lt thirtyEighthWins)

namespace PlotScale
theorem thirtyNinthJump : unit thirtyEighthEntry < thirtyNinthEntry :=
  Series.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtyEighthLarge)
end PlotScale

theorem thirtyNinthWins : thirtyEighthEntry < thirtyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtyEighthLarge)) PlotScale.thirtyNinthJump

end
end TreeColors

/- ColorTranscendence.lean -/
namespace TreeColors
noncomputable section
namespace Series

/-- There is no nonzero integer polynomial relation, even without the
normalization on the smallest exponent of X. -/
theorem transcendence (p : List Term) (c : Term → Int) (a : p ≠ []) (b : p.Nodup)
    (l : ∀ m ∈ p, c m ≠ 0) : ∃ k, coeff p c k ≠ 0 := by
  obtain ⟨m,t⟩ := List.exists_mem_of_ne_nil p a
  obtain ⟨u,⟨v,g,e⟩,h⟩ := naturalsLeast (fun i => ∃ x ∈ p, x.1 = i) ⟨_,m,t,rfl⟩
  have q (x : Term) (j : x ∈ p) : u ≤ x.1 := h _ ⟨x,j,rfl⟩
  let down (x : Term) : Term := (x.1-u,x.2)
  let up (x : Term) : Term := (x.1+u,x.2)
  have inv (x : Term) (j : x ∈ p) : up (down x) = x :=
    Prod.ext (Nat.sub_add_cancel (q x j)) rfl
  obtain ⟨d,r⟩ := Machine.boundOn p (fun x i => x.2 = i) (fun _ _ _ s z => s.symm.trans z)
  have f : Fits (p.length+d) (p.map down) (c ∘ up) := by
    refine ⟨?_,by rw [List.length_map];omega,⟨_,List.mem_map_of_mem g,?_⟩,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ b
      intro x y j k s w
      exact s ((inv x j).symm.trans ((congrArg up w).trans (inv y k)))
    · exact Nat.sub_eq_zero_of_le (Nat.le_of_eq e)
    intro y t
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp t
    rw [Function.comp_apply,inv x j]
    exact ⟨Nat.le_trans (r x j _ rfl) (Nat.le_add_left ..),l x j⟩
  obtain ⟨k,_,z⟩ := detects f
  refine ⟨k+u,fun eq => z (Eq.trans ?_ eq)⟩
  unfold coeff
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x j
  simp only [Function.comp_apply,inv x j,part,down]
  have := q x j
  simp only [show x.1-u ≤ k ↔ x.1 ≤ k+u by omega,show k-(x.1-u)=k+u-x.1 by omega]

end Series

end
end TreeColors

/- ColorModes.lean -/
namespace TreeColors
noncomputable section
namespace Modes
open Query Suite

abbrev Row := Tape → Int
abbrev Table := Tape → Row

def total (m : Nat) (p : Row) : Int := ((inputs m).map p).sum
def dim (m : Nat) : Int := 2^m
def dot (m : Nat) (p q : Row) := total m (fun x => p x * q x)

inductive Span : List Row → Row → Prop
  | nil : Span [] (fun _ => 0)
  | add {l u} (v : Row) (a : Int) : Span l u →
      Span (v::l) (fun y => a * v y + u y)

def signal (f : Tape → Bool) (x y : Tape) : Int :=
  if f (Wire.masked x y) then -1 else 1

def gain (m : Nat) (d : Int) (h a : Row) :=
  2 * d * dot m h a - dot m a a

def score (m : Nat) (d : Int) (H A : Table) :=
  total m (fun x => gain m d (H x) (A x))

/-- The fraction of squared error removed from the zero approximation
must be at least 3/4 on every finite input square. -/
def Compressed (H : Table) (r : Nat) :=
  ∃ (d : Int) (l : List Row) (A : Table), 0 < d ∧ l.length ≤ r ∧
    (∀ x, Span l (A x)) ∧ ∀ m, 3 * (dim m * d)^2 ≤ 4 * score m d H A

def Enough (n r : Nat) := ∀ f, Allowed n f → Compressed (signal f) r
def width (n : Nat) := minimum (Enough n)

end Modes

def fortiethEntry := Modes.width thirtyNinthEntry

namespace Modes
open Query Suite

theorem split (m) (p : Row) :
    total (m+1) p = total m (fun x => p (front false x)) +
      total m (fun x => p (front true x)) := by
  simp only [total,inputs,List.map_append,List.sum_append,List.map_map,Function.comp_def]

theorem size (m : Nat) : dim (m+1) = 2 * dim m := by
  rw [dim,dim,Int.pow_succ,Int.mul_comm]

theorem nonempty (m) : 0 < dim m := Int.pow_pos (by decide)

theorem constSum (m) (c : Int) : total m (fun _ => c) = dim m * c := by
  induction m with
  | zero => simp [total,inputs,dim]
  | succ m h => rw [split,h,size];grind

theorem addSum (m) (f g : Row) :
    total m (fun x => f x + g x) = total m f + total m g := by
  induction m generalizing f g with
  | zero => simp [total,inputs]
  | succ m h =>
    rw [split,split m f,split m g,h (fun x => f (front false x)) (fun x => g (front false x)),
      h (fun x => f (front true x)) (fun x => g (front true x))]
    omega

theorem mulSum (m) (c : Int) (f : Row) :
    total m (fun x => c * f x) = c * total m f := by
  induction m generalizing f with
  | zero => simp [total,inputs]
  | succ m h =>
    rw [split,split m f,h (fun x => f (front false x)),h (fun x => f (front true x)),Int.mul_add]

theorem leSum (m) {p q : Row} (h : ∀ x, p x ≤ q x) :
    total m p ≤ total m q := by
  induction m generalizing p q with
  | zero => simpa [total,inputs] using h Blank
  | succ m ih =>
    rw [split,split m q]
    exact Int.add_le_add (ih (fun _ => h _)) (ih (fun _ => h _))

theorem square (a : Int) : 0 ≤ a*a := by
  by_cases e : 0 ≤ a
  · exact Int.mul_nonneg e e
  have u := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -a)
  simpa only [Int.neg_mul_neg] using u

theorem norm (m) (f : Row) : 0 ≤ dot m f f := by
  have u := leSum m (p:=fun _ => 0) (q:=fun x => f x*f x) (fun x => square _)
  simpa [constSum,dot] using u

theorem Span.zero (l : List Row) : Span l (fun _ => 0) := by
  induction l with
  | nil => exact .nil
  | cons v l ih => simpa using Span.add v 0 ih

theorem Span.member {p : Row} {l : List Row} (e : p ∈ l) : Span l p := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    rcases List.mem_cons.mp e with rfl|a
    · simpa using Span.add p 1 (Span.zero l)
    simpa using Span.add v 0 (ih a)

theorem signalNorm (m f x) : dot m (signal f x) (signal f x) = dim m := by
  have e : (fun y => signal f x y * signal f x y) = (fun _ : Tape => (1 : Int)) := by
    funext y
    unfold signal
    split <;> decide
  rw [dot,e,constSum,Int.mul_one]

theorem enoughRows (n) : Enough n (2^horizon n) := by
  intro f h
  let l := (inputs (horizon n)).map (signal f)
  refine ⟨1,l,signal f,by decide,by simp [l,Suite.length],?_,?_⟩
  · intro x
    obtain ⟨y,u,e⟩ := sampleOf (horizon n) x
    apply Span.member
    refine List.mem_map.mpr ⟨y,u,?_⟩
    funext t
    have k : f (Wire.masked x t) = f (Wire.masked y t) := by
      apply universal n _ h
      intro i a
      unfold Wire.masked
      rw [e i a]
    simp only [signal,k]
  intro m
  simp only [score,gain,signalNorm,constSum]
  have := square (dim m)
  grind

theorem optimum (n) : Enough n (width n) ∧ ∀ r, Enough n r → width n ≤ r :=
  minimumSpec (P:=Enough n) ⟨_,enoughRows n⟩

end Modes

end
end TreeColors

/- ColorProject.lean -/
namespace TreeColors
noncomputable section
namespace Modes
open Query Suite

def mix (a b : Int) (p q : Row) : Row := fun y => a * p y + b * q y

theorem sym (m) (p q : Row) : dot m p q = dot m q p :=
  congrArg (total m) (funext (fun _ => Int.mul_comm _ _))

theorem linear (m) (a b) (p q u) :
    dot m (mix a b p q) u = a * dot m p u + b * dot m q u := by
  unfold dot
  rw [← mulSum,← mulSum,← addSum]
  apply congrArg (total m)
  funext y;unfold mix;grind

theorem addRow (m) (a) (v u h : Row) :
    dot m (fun y => a*v y+u y) h = a * dot m v h + dot m u h := by
  have e := linear m a 1 v u h
  unfold mix at e
  simpa using e

theorem dotSplit (m) (p q : Row) : dot (m+1) p q =
    dot m (p ∘ front false) (q ∘ front false) + dot m (p ∘ front true) (q ∘ front true) :=
  split m _

theorem null {m v} (e : dot m v v = 0) (u) : dot m v u = 0 := by
  induction m generalizing v u with
  | zero =>
    have h : v Blank = 0 := by
      simp [dot,total,inputs] at e
      exact (Int.mul_eq_zero.mp e).elim id id
    simp [dot,total,inputs,h]
  | succ m ih =>
    rw [dotSplit] at e ⊢
    have a := norm m (v ∘ front false)
    have b := norm m (v ∘ front true)
    rw [ih (by omega),ih (by omega),Int.zero_add]

def remove (m) (v a) := mix (dot m v v) (-(dot m v a)) a v

theorem Span.project {l a} (h : Span l a) (m) (v) :
    Span (l.map (remove m v)) (remove m v a) := by
  induction h with
  | nil =>
    have t : remove m v (fun _ => 0) = (fun _ => 0) := by
      funext; simp [remove,mix,dot,constSum]
    rw [t]; exact .nil
  | @add l u p t h ih =>
    have e : remove m v (fun y => t * p y + u y) =
        fun y => t * remove m v p y + remove m v u y := by
      funext y
      unfold remove mix
      rw [sym m v (fun y => t * p y + u y),addRow,sym m p v,sym m u v]
      grind
    rw [e]
    exact .add _ _ ih

theorem trim {l v a} (h : Span (v::l) a) (m) :
    Span (l.map (remove m v)) (remove m v a) := by
  cases h with
  | @add _ u _ t p =>
    have e : remove m v (fun y => t * v y + u y) = remove m v u := by
      funext
      unfold remove mix
      rw [sym m v (fun y => t * v y + u y),addRow,sym m u v]
      grind
    rw [e]
    exact p.project m v

theorem rowBound (m) (d : Int) (v h a : Row) :
    let s := dot m v v
    s^2 * gain m d h a ≤ gain m (s*d) h (remove m v a) +
      s*d^2 * (dot m h v)^2 := by
  dsimp only [gain,remove]
  rw [sym m h (mix _ _ _ _),linear,linear,sym m a (mix _ _ _ _),linear,
    sym m v (mix _ _ _ _),linear,sym m a h,sym m v h,sym m a v]
  have l := Int.mul_nonneg (norm m v) (square (d * dot m h v - dot m v a))
  grind

theorem peel {l v a} (h : Span (v::l) a) {m} (e : dot m v v = 0) :
    ∃ u, Span l u ∧ ∀ g d, gain m d g a = gain m d g u := by
  cases h with
  | @add _ u _ t p =>
    refine ⟨u,p,?_⟩
    intro g d
    unfold gain
    rw [sym m g (fun y => t * v y + u y),addRow,addRow,null e,null e,
      sym m u (fun y => t * v y + u y),addRow,null e,sym m u g]
    grind

end Modes

end
end TreeColors

/- ColorCapture.lean -/
namespace TreeColors
noncomputable section
namespace Modes
open Query Suite Classical

def Isometry (m) (H : Table) :=
  ∀ v, total m (fun x => (dot m (H x) v)^2) = dim m * dot m v v

theorem captured {m H} (h : Isometry m H) {l} {A : Table}
    (p : ∀ x, Span l (A x)) (d : Int) :
    score m d H A ≤ (l.length : Int) * dim m * d^2 := by
  generalize eq : l.length = k
  induction k generalizing A d l with
  | zero =>
    obtain rfl : l = [] := List.length_eq_zero_iff.mp eq
    have u : A = fun _ _ => 0 := by
      funext x
      have e (a) (v : Span [] a) : a = fun _ => 0 := by cases v; rfl
      exact e _ (p x)
    simp [u,score,gain,dot,constSum]
  | succ k ih =>
    cases l with
    | nil => simp at eq
    | cons v l =>
      simp only [List.length_cons,Nat.succ.injEq] at eq
      subst k
      rw [Int.natCast_add,Int.natCast_one]
      by_cases e : dot m v v = 0
      · let B (x) := choose (peel (p x) e)
        have r (x) : Span l (B x) := (choose_spec (peel (p x) e)).1
        have a : score m d H A = score m d H B :=
          congrArg (total m) (funext (fun x => (choose_spec (peel (p x) e)).2 _ _))
        rw [a]
        have z := Int.mul_nonneg (Int.le_of_lt (nonempty m)) (square d)
        have t := ih r d rfl
        grind
      let s := dot m v v
      have u : 0 < s := by have := norm m v;unfold s;omega
      let B := fun x => remove m v (A x)
      have g : s^2 * score m d H A ≤ score m (s*d) H B +
          s*d^2 * total m (fun x => (dot m (H x) v)^2) := by
        unfold score
        rw [← mulSum,← mulSum,← addSum]
        exact leSum m (fun x => rowBound m d v (H x) (A x))
      rw [h] at g
      have b : score m (s*d) H B ≤ (l.length : Int) * dim m * (s*d)^2 := by
        have a := ih (A:=B) (fun x => trim (p x) m) (s*d) (List.length_map _)
        exact a
      apply Int.le_of_mul_le_mul_left _ (Int.pow_pos (m:=2) u)
      unfold s at *
      grind

theorem fraction {m H r} (h : Isometry m H) (q : Compressed H r) :
    3 * 2^m ≤ 4 * r := by
  obtain ⟨d,l,A,u,f,p,g⟩ := q
  have a := captured h p d
  have b := g m
  have v := Int.mul_pos (nonempty m) (Int.pow_pos (m:=2) u)
  have t : 3 * dim m ≤ 4 * (l.length : Int) := by
    apply Int.le_of_mul_le_mul_left _ v
    grind
  apply Nat.le_trans _ (Nat.mul_le_mul_left 4 f)
  apply Int.ofNat_le.mp
  simpa [dim] using t

def loss (m) (d : Int) (H A : Table) :=
  total m (fun x => total m (fun y => (d * H x y - A x y)^2))

theorem error (m d f A) :
    loss m d (signal f) A + score m d (signal f) A = (dim m*d)^2 := by
  have t (h a : Row) : total m (fun y => (d*h y-a y)^2) + gain m d h a =
      d^2 * dot m h h := by
    have e : (fun y => (d*h y-a y)^2) =
        fun y => d^2 * (h y*h y) + ((-(2*d)) * (h y*a y) + a y*a y) := by
      funext y;grind
    rw [e,addSum,addSum,mulSum,mulSum]
    unfold gain dot
    grind
  unfold loss score
  rw [← addSum]
  simp only [t,signalNorm,constSum]
  grind

end Modes

end
end TreeColors

/- ColorWalsh.lean -/
namespace TreeColors
noncomputable section
namespace Modes
open Query Suite Threshold Wire

def matrix (m) := signal (fun x => parity x 0 false m)

theorem shift (x : Tape) b r k m :
    parity (front b x) (k+1) r m = parity x k r m := by
  induction m generalizing k r with
  | zero => rfl
  | succ m ih =>
    rw [parity,parity]
    exact ih _ _

theorem block (m) a b x y :
    matrix (m+1) (front a x) (front b y) =
    if a && b then -(matrix m x y) else matrix m x y := by
  have u : masked (front a x) (front b y) = front (a && b) (masked x y) := by
    funext i;cases i <;> rfl
  unfold matrix signal
  simp only [u,parity,front,Bool.false_xor,shift]
  cases e : a && b with
  | false => rfl
  | true =>
    have w := invert (masked x y) 0 false m
    simp only [Bool.not_false] at w
    rw [w]
    by_cases h : parity (masked x y) 0 false m = true <;> simp [h]

theorem doubling (m) (v : Row) (x) (a : Bool) :
    dot (m+1) (matrix (m+1) (front a x)) v =
      dot m (matrix m x) (v ∘ front false) +
      (if a then -1 else 1) * dot m (matrix m x) (v ∘ front true) := by
  rw [dotSplit]
  have e : matrix (m+1) (front a x) ∘ front false = matrix m x := by
    funext y;simp [block]
  have w : matrix (m+1) (front a x) ∘ front true =
      mix (if a then -1 else 1) 0 (matrix m x) (matrix m x) := by
    funext y
    cases a <;> simp [block,mix]
  rw [e,w,linear,Int.zero_mul,Int.add_zero]

theorem walsh (m : Nat) : Isometry m (matrix m) := by
  induction m with
  | zero =>
    intro v
    simp [dot,total,inputs,matrix,signal,parity,dim];grind
  | succ m ih =>
    intro v
    rw [split,← addSum]
    have e : (fun x => (dot (m+1) (matrix (m+1) (front false x)) v)^2 +
        (dot (m+1) (matrix (m+1) (front true x)) v)^2) =
        fun x => 2 * ((dot m (matrix m x) (v ∘ front false))^2 +
          (dot m (matrix m x) (v ∘ front true))^2) := by
      funext x
      rw [doubling,doubling];simp;grind
    rw [e,mulSum,addSum,ih,ih,size,dotSplit]
    grind

end Modes

end
end TreeColors

/- ColorBank.lean -/
namespace TreeColors
noncomputable section
namespace Modes
open Query Suite Threshold

def slice (f : Tape → Bool) (x : Tape) : Row :=
  if x 0 && x 1 then (fun _ => 0) else signal f x

theorem budget (f) (m) :
    3 * (dim m * 1)^2 ≤ 4 * score m 1 (signal f) (slice f) := by
  have t (m) (x : Tape) : gain m 1 (signal f x) (slice f x) =
      if x 0 && x 1 then 0 else dim m := by
    unfold slice gain
    split
    · simp [dot,constSum]
    rw [signalNorm];omega
  simp only [score,t]
  cases m with
  | zero => simp [total,dim,inputs,Blank]
  | succ m =>
    cases m with
    | zero => simp [total,dim,inputs,Blank,front]
    | succ m =>
      rw [split,split m,split m]
      simp only [front,Bool.false_and,Bool.true_and,ite_true,Bool.false_eq_true,
        ite_false,constSum,size]
      grind

def bank (s) (f : Tape → Bool) (a b : Bool) :=
  (inputs s).map fun t => signal f (front a (front b t))

theorem economical {s f} (u : Uniform f (s+2)) : Compressed (signal f) (3*2^s) := by
  let B := bank s f
  let l := B false false ++ B false true ++ B true false
  refine ⟨1,l,slice f,by decide,?_,?_,budget f⟩
  · simp only [l,B,bank,List.length_append,List.length_map,Suite.length]
    omega
  intro x
  unfold slice
  split
  · exact Span.zero _
  rename_i e
  apply Span.member
  obtain ⟨y,h,a⟩ := sampleOf s (fun i => x (i+2))
  have w : signal f (front (x 0) (front (x 1) y)) = signal f x := by
    funext z
    have q : f (Wire.masked (front (x 0) (front (x 1) y)) z) = f (Wire.masked x z) := by
      apply u
      intro i t
      match i with
      | 0 | 1 => rfl
      | j+2 =>
        have b : x (j+2) = y j := a j (by omega)
        simp only [Wire.masked,front,b]
    simp [signal,q]
  have v : signal f x ∈ B (x 0) (x 1) := List.mem_map.mpr ⟨y,h,w⟩
  unfold l
  simp only [List.mem_append]
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp [h₀,h₁] at v e <;> grind

theorem same {x y : Tape} {k i} (e : ∀ j, j < k → x (i+j) = y (i+j)) (b) :
    parity x i b k = parity y i b k := by
  induction k generalizing i b with
  | zero => rfl
  | succ k ih =>
    have a : x i = y i := by simpa using e 0 (Nat.zero_lt_succ k)
    rw [parity,parity,a]
    apply ih
    intro j t
    rw [show i+1+j=i+(j+1) by omega]
    exact e _ (by omega)

theorem parityCost (s r : Nat) : Compressed (matrix (s+2)) r ↔ 3*2^s ≤ r := by
  constructor
  · intro e
    have t := fraction (walsh _) e
    rw [Nat.pow_succ,Nat.pow_succ] at t
    omega
  intro e
  have u : Uniform (fun x => parity x 0 false (s+2)) (s+2) := by
    intro x y a
    exact same (fun j h => a _ (by omega)) _
  obtain ⟨d,l,A,v,p,b,q⟩ := economical u
  exact ⟨d,l,A,v,Nat.le_trans p e,b,q⟩

end Modes

end
end TreeColors

/- ColorDictionary.lean -/
namespace TreeColors
noncomputable section
namespace Modes
open Machine

theorem barrier {n} (a : 256 ≤ n) :
    3 * 2^(repeatOp PlotScale.unit (best n) (best n)) ≤ width n := by
  obtain ⟨p,e,l,u⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have g : n < best n := exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx
  have r := Threshold.reads (by omega : 4 ≤ best n) u
  apply (parityCost _ _).mp
  exact (optimum n).1 _ ⟨Threshold.device p e,⟨l,Nat.le_trans Threshold.fits a⟩,r⟩

theorem lower {n} (a : 256 ≤ n) : repeatOp PlotScale.unit (best n) n < width n := by
  have g : n < best n := exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx
  have h := PlotScale.iterMono (by omega : 4 ≤ n) (Nat.le_of_lt g) (best n)
  have v := @Nat.lt_two_pow_self (repeatOp PlotScale.unit (best n) (best n))
  have u := barrier a
  omega

end Modes

theorem thirtyNinthLarge : 256 ≤ thirtyNinthEntry :=
  Nat.le_trans thirtyEighthLarge (Nat.le_of_lt thirtyNinthWins)

namespace PlotScale
theorem fortiethJump : repeatOp unit (Machine.best thirtyNinthEntry) thirtyNinthEntry < fortiethEntry :=
  Modes.lower thirtyNinthLarge
end PlotScale

theorem fortiethWins : thirtyNinthEntry < fortiethEntry := by
  have h := thirtyNinthLarge
  have u : 4 ≤ thirtyNinthEntry := Nat.le_trans (by decide) h
  have b : thirtyNinthEntry < Machine.best thirtyNinthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < thirtyNinthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps u (by omega : 0 < Machine.best thirtyNinthEntry))
    PlotScale.fortiethJump

end
end TreeColors

/- ColorStacks.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Stacks
open Alphabet Stone

/-- A letter is an absolute position and a positive height. -/
def unpack (a : Nat) : Nat × Nat :=
  if h : ∃ z : Nat × Nat, pair z.1 z.2 = a then choose h else (0,0)

theorem packed (i j) : unpack (pair i j) = (i,j) := by
  have h : ∃ z : Nat × Nat, pair z.1 z.2 = pair i j := ⟨(i,j),rfl⟩
  rw [unpack,dite_eq_left h]
  obtain ⟨a,b⟩ := pairInj (choose_spec h)
  exact Prod.ext a b

inductive Spaced : Nat → Word → Prop
  | nil {t} : Spaced t []
  | cons {t i h w} : t ≤ i → 0 < h → Spaced (i+1) w → Spaced t (pair i h :: w)

def high : Word → Nat
  | [] => 0
  | x::w => max (unpack x).2 (high w)

def edge : Word → Nat
  | [] => 0
  | x::w => max (unpack x).1 (edge w)

def block (k t : Nat) (w : Word) := Spaced t w ∧ high w = k

def raise (w : Word) := w.map fun a => pair (unpack a).1 ((unpack a).2 + 1)

def fall (w : Word) := w.flatMap fun a =>
  if (unpack a).2 ≤ 1 then [] else [pair (unpack a).1 ((unpack a).2 - 1)]

def Stay (k : Nat) (P : Point) := Pure P ∧ ∀ t, P (block k t)

theorem Spaced.relax {t u w} (v : Spaced t w) (l : u ≤ t) : Spaced u w := by
  cases v with
  | nil => exact .nil
  | cons a b c => exact .cons (Nat.le_trans l a) b c

theorem Spaced.right {t w} (u : Spaced t w) (h : 0 < high w) : t ≤ edge w := by
  cases u with
  | nil => contradiction
  | cons a _ _ => rw [edge,packed]; exact Nat.le_trans a (Nat.le_max_left ..)

theorem Spaced.after {t w z} (u : Spaced t w) (v : Spaced (max t (edge w+1)) z) :
    Spaced t (w++z) := by
  induction u with
  | nil => exact v.relax (Nat.le_max_left ..)
  | @cons t i h w a b u ih =>
    apply Spaced.cons a b
    apply ih
    rw [edge,packed] at v
    exact v.relax (by simp only;omega)

theorem combine (w z) : high (w++z) = max (high w) (high z) := by
  induction w with
  | nil => simp [high]
  | cons a w ih => simp only [List.cons_append,high,ih,Nat.max_assoc]

theorem Spaced.raised {t w} (u : Spaced t w) :
    Spaced t (raise w) ∧ fall (raise w) = w ∧ max 1 (high (raise w)) = high w + 1 := by
  induction u with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons t i h w a b v ih =>
    rw [show raise (pair i h :: w) = pair i (h+1) :: raise w by simp [raise,packed]]
    refine ⟨.cons a (by omega) ih.1,?_,?_⟩
    · have e : fall (raise w) = w := ih.2.1
      unfold fall at e ⊢
      simp [packed,e,Nat.ne_of_gt b]
    simp only [high,packed]
    have l := ih.2.2
    omega

theorem lift {k t w} (v : block k (t+1) w) :
    ∃ z, block (k+1) t z ∧ fall z = w := by
  obtain ⟨a,b,c⟩ := v.1.raised
  refine ⟨pair t 1 :: raise w,⟨.cons (Nat.le_refl _) (by decide) a,?_⟩,?_⟩
  · rw [high,packed,← v.2];exact c
  unfold fall at *
  simpa [packed] using b

theorem product {i j P Q} (p : Stay i P) (q : Stay j Q) : Stay (max i j) (prod P Q) := by
  refine ⟨p.1.prod q.1,fun t => p.1.up (p.2 t) ?_⟩
  intro x a
  apply q.1.up (q.2 (max t (edge x+1)))
  intro y b
  exact ⟨a.1.after b.1,by rw [combine,a.2,b.2]⟩

theorem downMul (P Q : Point) :
    fold fall (prod P Q) = prod (fold fall P) (fold fall Q) := by
  funext p
  simp only [fold,prod,fall,Function.comp_def,List.flatMap_append]

theorem lifted {k P} (p : Stay k P) :
    ∃ U, Stay (k+1) U ∧ fold fall U = P := by
  let F : Point := fun r => ∃ t q, P q ∧ r = fun z => block (k+1) t z ∧ q (fall z)
  have fin (l) (h : ∀ r ∈ l, F r) :
      ∃ (u : Nat) (q : Test), P q ∧ ∀ z, block (k+1) u z → q (fall z) → allOf l z := by
    induction l with
    | nil => exact ⟨0,_,p.2 0,fun _ _ _ => by simp [allOf]⟩
    | cons r l ih =>
      obtain ⟨u,q,a,b⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
      obtain ⟨t,s,v,rfl⟩ := h r List.mem_cons_self
      refine ⟨max t u,_,p.1.meet v a,fun z e w => List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
      · exact ⟨⟨e.1.relax (Nat.le_max_left ..),e.2⟩,w.1⟩
      exact b z ⟨e.1.relax (Nat.le_max_right ..),e.2⟩ w.2
  have j : jointly F := by
    intro l h
    obtain ⟨u,q,a,b⟩ := fin l h
    obtain ⟨x,r,t⟩ := p.1.some (p.1.meet (p.2 (u+1)) a)
    obtain ⟨z,e,rfl⟩ := lift r
    exact ⟨z,b z e t⟩
  obtain ⟨U,u,g⟩ := extend j
  have y (t) {q} (a : P q) : U (fun z => block (k+1) t z ∧ q (fall z)) :=
    g ⟨t,q,a,rfl⟩
  refine ⟨U,⟨u,fun t => u.up (y t (p.2 0)) (fun _ h => h.1)⟩,?_⟩
  exact (p.1.eq (imagePure u fall) (fun _ h => u.up (y 0 h) (fun _ v => v.2))).symm

end Stacks

end
end TreeColors

/- ColorStackTower.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Stacks
open Stone Alphabet

structure Node (k : Nat) where
  val : Point
  stay : Stay k val
  idem : prod val val = val
  left : prod (fold fall val) val = val
  right : prod val (fold fall val) = val

def zero : Node 0 :=
  ⟨point [],⟨atWord _,fun _ => ⟨.nil,rfl⟩⟩,rfl,rfl,rfl⟩

theorem next {k} (u : Node k) : ∃ v : Node (k+1), fold fall v.val = u.val := by
  let P := u.val
  let S : Region := fun Q => Stay (k+1) Q ∧ fold fall Q = P
  have a : Compact S := by
    refine ⟨lifted u.stay,fun {_} h => h.1.1,?_⟩
    intro Q h
    refine ⟨⟨h.1,fun t => h.2 (fun _ b => b.1.2 t)⟩,?_⟩
    apply Eq.symm
    apply u.stay.1.eq (imagePure h.1 fall)
    intro p b
    apply h.2
    intro V v
    change fold fall V p
    rw [v.2]
    exact b
  let R := translate S P
  have y {U} (e : R U) : S U ∧ prod U P = U := by
    obtain ⟨V,v,rfl⟩ := e
    refine ⟨⟨?_,?_⟩,by rw [assoc,u.idem]⟩
    · simpa using product v.1 u.stay
    rw [downMul,v.2]
    exact u.right
  have m : ∀ {U V}, R U → R V → R (prod U V) := by
    intro U V r t
    have g := (y r).1
    have b := (y t).1
    refine ⟨prod U V,⟨?_,?_⟩,by rw [assoc,(y t).2]⟩
    · simpa using product g.1 b.1
    rw [downMul,g.2,b.2]
    exact u.idem
  obtain ⟨Q,q,i⟩ := idempotent (a.translate u.stay.1) m
  obtain ⟨⟨f,b⟩,v⟩ := y q
  have w : Stay (k+1) (prod P Q) := by simpa using product u.stay f
  have s : fold fall (prod P Q) = P := by rw [downMul,b];exact u.left
  have r : prod (prod P Q) P = prod P Q := by rw [assoc,v]
  refine ⟨⟨prod P Q,w,?_,?_,?_⟩,s⟩
  · rw [← assoc (prod P Q),r,assoc,i]
  · rw [s,← assoc];exact congrArg (fun x => prod x Q) u.idem
  rw [s,r]

def node : (k : Nat) → Node k
  | 0 => zero
  | k+1 => choose (next (node k))

def U (k) := (node k).val

theorem step (k) : fold fall (U (k+1)) = U k := choose_spec (next (node k))

theorem stays (k) : Stay k (U k) := (node k).stay

theorem adjacent (k) : prod (U k) (U (k+1)) = U (k+1) ∧
    prod (U (k+1)) (U k) = U (k+1) := by
  rw [← step k]
  exact ⟨(node _).left,(node _).right⟩

theorem absorb {i k} (a : i ≤ k) :
    prod (U i) (U k) = U k ∧ prod (U k) (U i) = U k := by
  induction a with
  | refl => exact ⟨(node _).idem,(node _).idem⟩
  | @step k _ ih =>
    constructor
    · calc
        _ = prod (U i) (prod (U k) (U (k+1))) := by rw [(adjacent k).1]
        _ = _ := by rw [← assoc,ih.1,(adjacent k).1]
    calc
      _ = prod (prod (U (k+1)) (U k)) (U i) := by rw [(adjacent k).2]
      _ = _ := by rw [assoc,ih.2,(adjacent k).2]

theorem rule (i j) : prod (U i) (U j) = U (max i j) := by
  rcases Nat.le_total i j with a|a
  · rw [Nat.max_eq_right a,(absorb a).1]
  rw [Nat.max_eq_left a,(absorb a).2]

end Stacks

end
end TreeColors

/- ColorDeal.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Stacks
open Stone Alphabet

def slide (k j : Nat) (w : Word) :=
  if j = 0 then [] else repeatOp fall (k-j) w

theorem slides {k j} (a : j ≤ k) : fold (slide k j) (U k) = U j := by
  by_cases b : j = 0
  · subst j
    funext p
    change U k (p ∘ slide k 0) = p []
    apply propext
    constructor
    · intro h
      obtain ⟨_,e⟩ := (stays k).1.some h
      exact e
    exact fun q => (stays k).1.all (fun _ => q)
  induction a with
  | refl =>
    have e : slide j j = id := by
      funext w; rw [slide,ite_eq_right b,Nat.sub_self];rfl
    rw [e];rfl
  | @step k t ih =>
    have h : slide (k+1) j = slide k j ∘ fall := by
      funext w
      have v : j ≤ k := t
      have l : (k+1)-j = (k-j)+1 := by omega
      simp only [slide,ite_eq_right b,Function.comp_apply,l]
      exact Vectors.turn ..
    rw [h]
    change fold (slide k j) (fold fall (U (k+1))) = U j
    rw [step,ih]

abbrev Card := Nat × Word

def deal (k : Nat) (w : Word) (D : List Card) :=
  D.flatMap fun a => (List.range (k+1)).map fun j =>
    (max a.1 j, a.2 ++ slide k j w)

def hand (k : Nat) (x : Nat → Word) : Nat → List Card
  | 0 => [(0,[])]
  | m+1 => deal k (x m) (hand k x m)

def ready (C : Word → Nat) (c : Rate) (k : Nat) (a : Card) :=
  ∀ j, j < k+1 → U j (fun z => C (a.2 ++ z) = c (max a.1 j))

variable {k : Nat} {C : Word → Nat} {c : Rate} {a : Card}

theorem distribute (r : ready C c k a) :
    U k (fun w => ∀ j, j < k+1 → ready C c k (max a.1 j,a.2 ++ slide k j w)) := by
  apply Grove.meetAll (stays k).1
  intro j b
  unfold ready
  apply Grove.meetAll (a:=k+1) (stays k).1
  intro i h
  have e := r (max j i) (by omega)
  rw [← rule j i,← slides (k:=k) (j:=j) (by omega)] at e
  simpa only [prod,fold,Function.comp_def,List.append_assoc,Nat.max_assoc] using e

def Ready (C : Word → Nat) (c : Rate) (k : Nat) (D : List Card) :=
  ∀ a ∈ D, ready C c k a

theorem chooseMore {D} (r : Ready C c k D) (t : Nat) :
    ∃ w, block k t w ∧ Ready C c k (deal k w D) := by
  let F : Card → Test := fun a w =>
    ∀ j, j < k+1 → ready C c k (max a.1 j,a.2 ++ slide k j w)
  have s : U k (allOf (D.map F)) := by
    apply (stays k).1.inter
    intro p e
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp e
    exact distribute (r a m)
  obtain ⟨w,b,h⟩ := (stays k).1.some ((stays k).1.meet ((stays k).2 t) s)
  refine ⟨w,b,?_⟩
  intro x l
  obtain ⟨a,u,v⟩ := List.mem_flatMap.mp l
  obtain ⟨j,p,rfl⟩ := List.mem_map.mp v
  exact h _ (List.mem_map_of_mem u) j (List.mem_range.mp p)

def fence (t : Nat) (x : Nat → Word) : Nat → Nat
  | 0 => t
  | i+1 => edge (x i)+1

def Chain (k t : Nat) (x : Nat → Word) := ∀ i, block k (fence t x i) (x i)

theorem infinite (k t : Nat) (C : Word → Nat) {n} (u : ∀ x, C x < n) :
    ∃ x, Chain k t x ∧ ∃ c : Rate, ∀ m, ∀ a ∈ hand k x m, C a.2 = c a.1 := by
  have z (j) := Grove.dye (stays j).1 C (List.range n) (fun x => List.mem_range.mpr (u x))
  let c (j) := choose (z j)
  let S := Nat × Subtype (Ready C c k)
  have b : Ready C c k [(0,[])] := by
    intro a e j _
    rw [List.mem_singleton.mp e]
    simpa using (show U j (fun w => C w = c j) from choose_spec (z j))
  let ask := fun s : S => chooseMore s.2.property s.1
  let pick := fun s : S => choose (ask s)
  let run : Nat → S := Nat.rec (t,⟨_,b⟩) (fun _ s =>
      (edge (pick s)+1,⟨_,(choose_spec (ask s)).2⟩))
  let x (j) := pick (run j)
  have hs (m) : hand k x m = (run m).2.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [hand,ih]
  refine ⟨x,?_,c,?_⟩
  · intro i
    have l : fence t x i = (run i).1 := by cases i <;> rfl
    rw [l]
    exact (choose_spec (ask (run i))).1
  intro m a e
  rw [hs] at e
  have p : C (a.2 ++ []) = c (max a.1 0) :=
    (run m).2.property a e 0 (Nat.succ_pos _)
  simpa using p

end Stacks

end
end TreeColors

/- ColorFiniteDye.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace FiniteDye
open Alphabet Ramsey

def marks (C : Paint) : Rate := fun i =>
  if h : ∃ w, encode w = i then C (choose h) else 0

theorem lookup (C : Paint) (w) : marks C (encode w) = C w := by
  have u : ∃ v, encode v = encode w := ⟨w,rfl⟩
  rw [marks,dite_eq_left u,inj (choose_spec u)]

def Bad (n : Nat) (V : Nat → Paint → Prop) (M : Nat) :=
  ∃ C, (∀ w, C w < n) ∧ ¬V M C

def Prefix (n : Nat) (V : Nat → Paint → Prop) (k) (x : Rate) :=
  ∃ M ≥ k, ∃ C, (∀ w, C w < n) ∧ ¬V M C ∧ Agree k x (marks C)

theorem menu {n} (h : 0 < n) (V) : Menus (Prefix n V) := by
  constructor
  · rintro i j x y l g ⟨M,b,C,u,w,t⟩
    exact ⟨M,by omega,C,u,w,fun r a => (g r a).symm.trans (t r (by omega))⟩
  intro i
  refine ⟨List.range n,?_⟩
  rintro k x l ⟨M,b,C,u,w,t⟩
  rw [List.mem_range,t _ l,marks]
  split
  · exact u _
  exact h

theorem eventual {n} (h : 0 < n) (V : Nat → Paint → Prop)
    (lim : ∀ C : Paint, (∀ w, C w < n) → ∃ b, ∃ W : List Word,
      ∀ M ≥ b, ∀ D : Paint, (∀ w ∈ W, C w = D w) → V M D)
    (base : Bad n V 0) : Peak (Bad n V) (peak (Bad n V)) := by
  have stop : ¬∀ j, ∃ N ≥ j, Bad n V N := by
    intro u
    have many (j) : ∃ k ≥ j, ∃ x, Prefix n V k x := by
      obtain ⟨k,a,C,b,v⟩ := u j
      exact ⟨k,a,marks C,k,Nat.le_refl _,C,b,v,fun _ _ => rfl⟩
    obtain ⟨x,t⟩ := compactPlay (menu h V) many
    have bound (w) : x (encode w) < n := by
      obtain ⟨_,_,C,a,_,e⟩ := t (encode w+1)
      rw [e _ (Nat.lt_succ_self _),lookup]
      exact a w
    obtain ⟨b,W,d⟩ := lim (fun w => x (encode w)) bound
    obtain ⟨z,r⟩ := Machine.boundOn W (fun w k => encode w = k)
      (fun _ _ _ a c => a.symm.trans c)
    obtain ⟨M,y,D,_,v,e⟩ := t (b+z+1)
    apply v (d M (by omega) D _)
    intro w g
    have l := r w g _ rfl
    exact (e _ (by omega : encode w < b+z+1)).trans (lookup D w)
  obtain ⟨j,b⟩ := Classical.not_forall.mp stop
  exact hasPeak (b:=j) (fun N a => Nat.le_of_not_ge (fun v => b ⟨N,v,a⟩)) ⟨0,base⟩

end FiniteDye

end
end TreeColors

/- ColorStackSize.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Stacks
open Alphabet Ramsey FiniteDye

def span (n : Nat) (x : Nat → Word) := Front.length n (edge ∘ x)

def Found (n N : Nat) (C : Paint) :=
  ∃ x, Chain n n x ∧ edge (x (span n x)) < N ∧
    ∃ c : Rate, ∀ a ∈ hand n x (span n x+1), C a.2 = c a.1

def run (n) := peak (FiniteDye.Bad n (Found n))

end Stacks

def fortyFirstEntry := Stacks.run fortiethEntry

namespace Stacks
open Alphabet Ramsey FiniteDye

theorem exactRun {n} (h : 0 < n) : Peak (FiniteDye.Bad n (Found n)) (run n) := by
  apply eventual h
  · intro C b
    obtain ⟨x,r,c,a⟩ := infinite n n C b
    refine ⟨edge (x (span n x))+1,(hand n x (span n x+1)).map Prod.snd,?_⟩
    intro M s D u
    refine ⟨x,r,s,c,?_⟩
    intro y p
    exact (u y.2 (List.mem_map_of_mem p)).symm.trans (a _ _ p)
  exact ⟨fun _ => 0,fun _ => h,fun ⟨_,_,t,_⟩ => Nat.not_lt_zero _ t⟩

theorem add {k x m a j} (v : a ∈ hand k x m) (l : j ≤ k) :
    (max a.1 j,a.2 ++ slide k j (x m)) ∈ hand k x (m+1) :=
  List.mem_flatMap.mpr ⟨_,v,List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩⟩

theorem keep {k x m a} (v : a ∈ hand k x m) {t} (l : m ≤ t) : a ∈ hand k x t := by
  induction l with
  | refl => exact v
  | step _ ih =>
    simpa [slide] using add ih (Nat.zero_le k)

theorem single {n} (h : 0 < n) (x) {i j} (l : i < j) : (n,x i) ∈ hand n x j := by
  have e : (0,[]) ∈ hand n x i :=
    keep (m:=0) (by simp [hand]) (Nat.zero_le i)
  apply keep (m:=i+1) _ l
  simpa [slide,Nat.ne_of_gt h,repeatOp] using add e (Nat.le_refl n)

theorem ordered {n x} (h : 0 < n) (v : Chain n n x) :
    Increases (edge ∘ x) ∧ n ≤ edge (x 0) := by
  have b (i) := (v i).1.right (by rw [(v i).2];exact h)
  exact ⟨increasesOfStep (fun i => (show edge (x i)+1 ≤ edge (x (i+1)) from b (i+1))),b 0⟩

theorem extent {n} (h : 4 ≤ n) :
    Front.speed (Front.speed (Front.gain n)) ≤ run n := by
  have u : 0 < n := by omega
  apply (exactRun u).2
  refine ⟨fun w => Front.tint n (edge w),fun _ => (Front.chosen h _).1.1,?_⟩
  rintro ⟨x,b,l,c,e⟩
  let f := edge ∘ x
  have t : Front.pivot n f ≤ Front.length n f := by
    unfold Front.length Front.pivot
    rw [Front.many,Front.chain,Front.many,Front.chain]
    exact Nat.le_trans (Front.later ..) (Front.later ..)
  have s (i) (a : i ≤ Front.length n f) : Front.tint n (f i) = c n :=
    e _ (single u x (Nat.lt_succ_of_le a))
  have k := Grove.endpoint h (ordered u b).1 (ordered u b).2
    ((s 0 (Nat.zero_le _)).trans (s _ t).symm)
  exact Nat.not_lt_of_le k l

open PlotScale Front

theorem jump {x n} (h : 4 ≤ n) (l : n ≤ x) : repeatOp unit x n < speed x := by
  have v : 4 ≤ x := by omega
  have b : repeatOp unit x n ≤ Stair.layer 1 x := iterMono h l x
  have t : Stair.layer 1 x < Stair.layer 2 x := by
    change Stair.layer 1 x < repeatOp (Stair.layer 1) x x
    have e : ∀ j, 0 < j → Stair.layer 1 x ≤ repeatOp (Stair.layer 1) j x := by
      rintro (_|j) u
      · omega
      rw [Vectors.turn]
      have r := Stair.grows 1 x v
      exact Nat.le_trans (Nat.le_add_right ..) (Stair.iterUp (Stair.grows 1) (by omega) j)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    exact Nat.lt_of_le_of_lt (e j (by omega))
      (Stair.grows 1 _ (Nat.le_trans v (Nat.le_trans (Nat.le_add_right ..)
        (Stair.iterUp (Stair.grows 1) v j))))
  exact Nat.lt_of_le_of_lt b (Nat.lt_of_lt_of_le t (Stair.higher v (by omega : 2 ≤ x)))

theorem boost {n} (h : 4 ≤ n) : n < speed (gain n) := by
  have b := cutUp h n
  exact Nat.lt_of_le_of_lt b (Stair.grows _ _ (Nat.le_trans h b))

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (speed (gain n)) n < run n :=
  Nat.lt_of_lt_of_le (jump h (Nat.le_of_lt (boost h))) (extent h)

end Stacks

theorem fortiethLarge : 256 ≤ fortiethEntry :=
  Nat.le_trans thirtyNinthLarge (Nat.le_of_lt fortiethWins)

namespace PlotScale
theorem fortyFirstJump : repeatOp unit (Front.speed (Front.gain fortiethEntry)) fortiethEntry < fortyFirstEntry :=
  Stacks.lower (Nat.le_trans (by decide : 4 ≤ 256) fortiethLarge)
end PlotScale

theorem fortyFirstWins : fortiethEntry < fortyFirstEntry := by
  have h : 4 ≤ fortiethEntry := Nat.le_trans (by decide) fortiethLarge
  have s := Stacks.boost h
  exact Nat.lt_trans (PlotScale.steps h (by omega : 0 < Front.speed (Front.gain fortiethEntry)))
    PlotScale.fortyFirstJump

end
end TreeColors

/- ColorRelabel.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Relabel
open Vectors Ideals

abbrev Sheet := (d : Nat) × Poly d

variable {d e : Nat}

def Injects (f : Fin d → Fin e) := ∀ i j, f i = f j → i = j
def Ordered (f : Fin d → Fin e) := ∀ i j, i.val < j.val → (f i).val < (f j).val

def send (f : Fin d → Fin e) (x : Vec d) : Vec e := fun j =>
  if h : ∃ i, f i = j then x (choose h) else 0

def rename (f : Fin d → Fin e) (p : Poly d) : Poly e :=
  fun y => decide (∃ x, p x = true ∧ send f x = y)

inductive Made (G : Sheet → Prop) : {d : Nat} → Poly d → Prop
  | nil {d : Nat} : Made G (d:=d) (fun _ => false)
  | gen {d : Nat} {p : Poly d} : G ⟨d,p⟩ → Made G p
  | add {d : Nat} {p q : Poly d} : Made G p → Made G q → Made G (Ideals.add p q)
  | mul {d : Nat} {p : Poly d} (a) : Made G p → Made G (shift a p)
  | move {d e : Nat} {p : Poly d} {f : Fin d → Fin e} :
      Injects f → Made G p → Made G (rename f p)

def Old (s : Nat → Sheet) (i) (p : Sheet) := ∃ j < i, s j = p
def Bounds (t : Nat) (p : Sheet) := p.1 ≤ t^3 ∧ Small t p.2
def Play (n k) (s : Nat → Sheet) :=
  ∀ i, i < k → Bounds (n+i) (s i) ∧ ¬Made (Old s i) (s i).2

def run (n) := peak (fun k => ∃ s, Play n k s)

end Relabel

def fortySecondEntry := Relabel.run fortyFirstEntry

namespace Relabel
open Vectors Ideals
variable {d e : Nat} {f : Fin d → Fin e}

theorem Ordered.one (a : Ordered f) : Injects f := by
  intro i j v
  apply Fin.ext
  have h := a i j
  have w := a j i
  rw [v] at h w
  omega

theorem atImage (u : Injects f) (x : Vec d) (i) : send f x (f i) = x i := by
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  rw [send,dite_eq_left h,u _ _ (choose_spec h)]

theorem respects {x y : Vec d} (e : Before x y) (a : Ordered f) :
    Before (send f x) (send f y) := by
  obtain ⟨i,g,t⟩ := e
  refine ⟨f i,by rw [atImage a.one,atImage a.one];exact g,?_⟩
  intro j w
  by_cases p : ∃ r, f r = j
  · obtain ⟨r,rfl⟩ := p
    rw [atImage a.one,atImage a.one]
    apply t
    have z : i ≠ r := fun v => by subst i;omega
    have h := a r i
    omega
  rw [send,send,dite_eq_right p,dite_eq_right p]

theorem mainTerm {p : Poly d} {x} (l : Lead p x) (a : Ordered f) :
    Lead (rename f p) (send f x) := by
  refine ⟨decide_eq_true ⟨x,l.1,rfl⟩,?_⟩
  intro z h
  obtain ⟨y,t,rfl⟩ := of_decide_eq_true h
  exact (l.2 _ t).imp (congrArg (send f)) (fun r => respects r a)

theorem subsequence (x : Vec d) (y : Vec e) (h : Words.Fits (List.ofFn x) (List.ofFn y)) :
    ∃ g : Fin d → Fin e, Ordered g ∧ ∀ i, x i ≤ y (g i) := by
  induction e generalizing d with
  | zero =>
    have v := h.short
    rw [List.length_ofFn,List.length_ofFn] at v
    obtain rfl : d = 0 := by omega
    exact ⟨id,fun _ _ u => u,fun i => Fin.elim0 i⟩
  | succ e ih =>
    cases d with
    | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ d =>
      rw [List.ofFn_succ (f:=y)] at h
      have skip (t : Words.Fits (List.ofFn x) (List.ofFn (fun j : Fin e => y j.succ))) :
          ∃ g : Fin (d+1) → Fin (e+1), Ordered g ∧ ∀ i, x i ≤ y (g i) := by
        obtain ⟨g,a,b⟩ := ih _ _ t
        exact ⟨fun i => (g i).succ,fun i j l => Nat.succ_lt_succ (a i j l),b⟩
      rw [List.ofFn_succ] at h
      cases h with
      | drop t => apply skip;rw [List.ofFn_succ];exact t
      | keep a t =>
        obtain ⟨g,b,c⟩ := ih _ _ t
        let r : Fin (d+1) → Fin (e+1) := Fin.cases (0 : Fin (e+1)) (fun i => (g i).succ)
        refine ⟨r,?_,?_⟩
        · intro i j l
          induction j using Fin.cases with
          | zero => exact False.elim (Nat.not_lt_zero _ l)
          | succ j =>
            induction i using Fin.cases with
            | zero => exact Nat.succ_pos _
            | succ i => exact Nat.succ_lt_succ (b i j (Nat.lt_of_succ_lt_succ l))
        intro i
        induction i using Fin.cases with
        | zero => exact a
        | succ i => exact c i

theorem stretch (x : Vec d) (y : Vec e) (h : Words.Fits (List.ofFn x) (List.ofFn y)) :
    ∃ f : Fin d → Fin e, Ordered f ∧ Fits (send f x) y := by
  obtain ⟨g,a,b⟩ := subsequence x y h
  refine ⟨g,a,?_⟩
  intro j
  unfold send
  split
  next v => have z := b (choose v);rw [choose_spec v] at z;exact z
  exact Nat.zero_le _

end Relabel

end
end TreeColors

/- ColorSymmetry.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Relabel
open Vectors Ideals
variable {d : Nat} {G H : Sheet → Prop} {p q : Poly d}

theorem carry (h : ∀ p, G p → H p) (t : Made G p) : Made H p := by
  induction t with
  | nil => exact .nil
  | gen a => exact .gen (h _ a)
  | add _ _ a b => exact .add a b
  | mul v _ a => exact .mul v a
  | move v _ a => exact .move v a

theorem restore (a : Made G (Ideals.add p q)) (b : Made G q) : Made G p := by
  have e : Ideals.add (Ideals.add p q) q = p := by
    funext x;unfold Ideals.add;cases p x <;> cases q x <;> rfl
  exact e ▸ Made.add a b

theorem supportBound (h : ∀ p, G p → Bounded p.2) (a : Made G p) : Bounded p := by
  induction a with
  | nil => exact ⟨0,fun _ e => by contradiction⟩
  | gen t => exact h _ t
  | @add _ p q _ _ a b =>
    exact finiteSpan (G:=Bounded) (fun _ => id) (.sum (.gen a) (.gen b))
  | mul v _ b => exact finiteSpan (G:=Bounded) (fun _ => id) (.mul v (.gen b))
  | @move _ _ _ f _ _ b =>
    obtain ⟨t,l⟩ := b
    refine ⟨t,?_⟩
    intro x e
    obtain ⟨y,m,rfl⟩ := of_decide_eq_true e
    intro i
    unfold send
    split
    · exact l y m _
    exact Nat.zero_le _

theorem lead {p : Poly d} (a : Bounded p) (b : ¬Made G p) : ∃ x, Lead p x := by
  apply Ideals.leading (G:=fun _ => False) a
  intro s
  apply b
  clear b a
  induction s with
  | nil => exact .nil
  | gen h => exact False.elim h
  | sum _ _ x y => exact .add x y
  | mul v _ x => exact .mul v x

def Fresh (s : Nat → Sheet) (i : Nat) (x : Vec (s i).1) :=
  ∃ p, Made (Old s (i+1)) p ∧ ¬Made (Old s i) p ∧ Lead p x

theorem separate {s : Nat → Sheet} {i j} (b : ∀ k, Bounded (s k).2) (l : i < j)
    {x y} (a : Fresh s i x) (v : Fresh s j y)
    (m : ∀ z, Before z y → ¬Fresh s j z)
    (t : Words.Fits (List.ofFn x) (List.ofFn y)) : False := by
  obtain ⟨p,g,_,w⟩ := a
  obtain ⟨q,h,u,r⟩ := v
  obtain ⟨f,e,k⟩ := stretch _ _ t
  let z := send f x
  have jg : Made (Old s j) p := carry (fun _ ⟨t,g,b⟩ => ⟨t,by omega,b⟩) g
  let R := shift (gap y z) (rename f p)
  have M : Made (Old s j) R := .mul _ (.move e.one jg)
  have L : Lead R y := by
    have D : plus (gap y z) z = y := funext (fun i => Nat.sub_add_cancel (k i))
    have c : Lead R (plus (gap y z) z) := shifted (mainTerm w e)
    rwa [D] at c
  have m' : Made (Old s (j+1)) R := carry (fun _ ⟨t,g,b⟩ => ⟨t,by omega,b⟩) M
  have B := Made.add h m'
  have n : ¬Made (Old s j) (Ideals.add q R) := fun z => u (restore z M)
  obtain ⟨x,t⟩ := lead (supportBound (fun _ ⟨d,_,w⟩ => w ▸ b d) B) n
  exact m _ (cancel r L t) ⟨_,B,n,t⟩

theorem stops (s : Nat → Sheet) (b : ∀ k, Bounded (s k).2) :
    ∃ i, Made (Old s i) (s i).2 := by
  apply Classical.byContradiction
  intro g
  have new (i) : ∃ x, Fresh s i x := by
    have h : ¬Made (Old s i) (s i).2 := fun m => g ⟨i,m⟩
    obtain ⟨x,t⟩ := lead (b i) h
    exact ⟨x,_,.gen ⟨i,Nat.lt_succ_self _,rfl⟩,h,t⟩
  obtain ⟨w,p⟩ := Classical.axiomOfChoice (fun i => least _ (new i))
  obtain ⟨i,j,l,e⟩ := Embeds.higman naturalOrder (fun i => List.ofFn (w i))
  exact separate b l (p i).1 (p j).1 (p j).2 e

theorem finiteBasis (A : Sheet → Prop) (g : ∀ p, A p → Bounded p.2) :
    ∃ L : List Sheet, (∀ p ∈ L, A p) ∧ ∀ p : Sheet, A p → Made (fun s => s ∈ L) p.2 := by
  apply Classical.byContradiction
  intro u
  let B := {l : List Sheet // ∀ p ∈ l, A p}
  have step (l : B) : ∃ p : Sheet, A p ∧ ¬Made (fun q => q ∈ l.val) p.2 := by
    apply Classical.byContradiction
    exact fun h => u ⟨l.val,l.property,fun _ b => Classical.byContradiction (fun z => h ⟨_,b,z⟩)⟩
  let pick := fun l => choose (step l)
  let more := fun l : B => (⟨pick l :: l.val,List.forall_mem_cons.mpr
    ⟨(choose_spec (step l)).1,l.property⟩⟩ : B)
  let state : Nat → B := Nat.rec ⟨[],by simp⟩ (fun _ => more)
  let s := fun i => pick (state i)
  have before {i j} (t : j < i) : s j ∈ (state i).val := by
    induction t with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  obtain ⟨i,t⟩ := stops s (fun j => g _ (choose_spec (step (state j))).1)
  exact (choose_spec (step (state i))).2 (carry (by rintro _ ⟨j,l,rfl⟩;exact before l) t)

end Relabel

end
end TreeColors

/- ColorVariableWidth.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Relabel
open Vectors Ideals

theorem finiteChoices (t : Nat) : ∃ L : List Sheet, ∀ s, Bounds t s → s ∈ L := by
  have w (d) : ∃ l : List (Poly d), ∀ p, Small t p → p ∈ l := by
    obtain ⟨u,a⟩ := boxes d t
    obtain ⟨l,h⟩ := masks u
    refine ⟨l,fun p b => ?_⟩
    have m : Ideals.mask u p = p := by
      funext y
      by_cases v : y ∈ u
      · exact ite_eq_left v
      have n : p y = false := Bool.eq_false_iff.mpr (fun e => v (a _ (b _ e)))
      simp [Ideals.mask,v,n]
    exact m ▸ h p
  obtain ⟨L,r⟩ := Classical.axiomOfChoice w
  refine ⟨(List.range (t^3+1)).flatMap (fun d => (L d).map (Sigma.mk d)),?_⟩
  rintro ⟨d,p⟩ ⟨e,u⟩
  exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (Nat.lt_succ_of_le e),List.mem_map_of_mem
    (r d p u)⟩

theorem options (n) : Menus (Play n) := by
  constructor
  · intro k m s t w v h i a
    have e := h i (by omega)
    rw [← v i a]
    exact ⟨e.1,fun u => e.2 (carry (fun _ ⟨j,b,y⟩ => ⟨j,b,(v _ (by omega)).trans y⟩) u)⟩
  intro i
  obtain ⟨l,h⟩ := finiteChoices (n+i)
  exact ⟨l,fun e u => h _ (u i e).1⟩

theorem exactRun (n : Nat) :
    Peak (fun k => ∃ s, Play n k s) (run n) := by
  apply finitePlay (options n) ⟨fun _ => ⟨0,fun _ => false⟩,fun _ h => by omega⟩
  intro s v
  have u (i) := v (i+1) i (Nat.lt_succ_self _)
  obtain ⟨i,k⟩ := stops s (fun j => ⟨_,(u j).1.2⟩)
  exact (u i).2 k

open Abelian
variable {d e : Nat}

def slots (r) (x : Vec d) := (List.finRange d).filter (fun i => decide (r < x i))

theorem size (r) (x : Vec d) : rank r (List.ofFn x) = (slots r x).length := by
  have g (s) : rank r s = (s.filter fun i => decide (r < i)).length := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      by_cases l : r < a <;> simp [rank,l,ih]
  have t : List.ofFn x = (List.finRange d).map x := by
    apply List.ext_getElem <;> simp
  rw [g,t,List.filter_map,List.length_map]
  rfl

theorem increases {x : Vec d} {y : Vec e} {f : Fin d → Fin e} (m : Injects f)
    (b : ∀ i, x i ≤ y (f i)) (r) :
    rank r (List.ofFn x) ≤ rank r (List.ofFn y) := by
  have a : ((slots r x).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.Pairwise.filter _ (List.nodup_finRange _)).imp
      (fun {_ _} u z => u (m _ _ z))
  have g : (slots r x).map f ⊆ slots r y := by
    intro i v
    obtain ⟨j,t,rfl⟩ := List.mem_map.mp v
    have w : r < x j := of_decide_eq_true (List.mem_filter.mp t).2
    exact List.mem_filter.mpr ⟨List.mem_finRange _,
      decide_eq_true (Nat.lt_of_lt_of_le w (b j))⟩
  rw [size,size]
  simpa using a.length_le_of_subset g

end Relabel

end
end TreeColors

/- ColorRankPlay.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Relabel
open Vectors Ideals Abelian

def exponent (s : Shape) : Vec s.length := fun i => s[i.val]
def mono (s : Shape) : Sheet := ⟨s.length, lone (exponent s)⟩

theorem rebuild (s) : List.ofFn (exponent s) = s := List.ofFn_getElem

theorem inherited {s : Nat → Shape} {m d} {p : Poly d} (h : Made (Old (mono ∘ s) m) p)
    {x} (u : p x = true) : ∃ i < m, ∀ r, rank r (s i) ≤ rank r (List.ofFn x) := by
  induction h with
  | nil => contradiction
  | @gen d p g =>
    obtain ⟨i,v,e⟩ := g
    have w (t : Sheet) (l : t = mono (s i)) (x : Vec t.1) (y : t.2 x = true) :
        ∀ r, rank r (s i) ≤ rank r (List.ofFn x) := by
      subst t
      have b : x = exponent (s i) := of_decide_eq_true y
      change ∀ r, rank r (s i) ≤ rank r (@List.ofFn Nat (s i).length x)
      rw [b,rebuild]
      exact fun _ => Nat.le_refl _
    exact ⟨i,v,w ⟨d,p⟩ e.symm x u⟩
  | add _ _ a b => exact (support u).elim a b
  | mul v _ ih =>
    unfold shift at u
    split at u
    · obtain ⟨i,t,b⟩ := ih u
      exact ⟨i,t,fun r => Nat.le_trans (b r) (increases (f:=id)
        (fun _ _ h => h) (fun _ => Nat.sub_le ..) r)⟩
    contradiction
  | @move d e _ f g _ ih =>
    obtain ⟨y,k,rfl⟩ := of_decide_eq_true u
    obtain ⟨i,t,b⟩ := ih k
    exact ⟨i,t,fun r => Nat.le_trans (b r)
      (increases g (fun j => Nat.le_of_eq (atImage g y j).symm) r)⟩

theorem fit {s n t} (a : Budget n t s) (l : n ≤ t) : Bounds t (mono s) := by
  have u (z : Shape) (p : ∀ j ∈ z, 0 < j ∧ j ≤ n) : z.length ≤ z.sum := by
    induction z with
    | nil => exact Nat.le_refl _
    | cons x z ih =>
      obtain ⟨v,w⟩ := List.forall_mem_cons.mp p
      have := ih w
      rw [List.length_cons,List.sum_cons]
      omega
  refine ⟨Nat.le_trans (u s a.1) (Nat.le_trans a.2 ?_),?_⟩
  · rw [Nat.pow_succ,Nat.pow_two];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul l l)
  intro y e
  have h : y = exponent s := of_decide_eq_true e
  rw [h]
  exact fun i => Nat.le_trans (a.1 _ (List.get_mem s i)).2 l

theorem fromRanks (n) : finish n n - n ≤ run n := by
  obtain ⟨x,g,b⟩ := Abelian.strategy n n
  let s := fun i => x (n+i)
  apply (exactRun n).2
  refine ⟨mono ∘ s,?_⟩
  intro i v
  refine ⟨fit (g (n+i) (by omega) (by omega)) (by omega),?_⟩
  intro e
  have w : (mono (s i)).2 (exponent (s i)) = true := decide_eq_true rfl
  obtain ⟨j,t,z⟩ := inherited e w
  obtain ⟨r,_,h⟩ := b (n+j) (n+i) (by omega) (by omega) (by omega)
  have p : rank r (s j) ≤ rank r (List.ofFn (exponent (s i))) := z r
  rw [rebuild] at p
  exact Nat.not_lt_of_ge p h

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < run n := by
  have t := fromRanks n
  have r := Reactor.payoff h
  omega

end Relabel

theorem fortyFirstLarge : 256 ≤ fortyFirstEntry :=
  Nat.le_trans fortiethLarge (Nat.le_of_lt fortyFirstWins)

namespace PlotScale
theorem fortySecondJump : unit fortyFirstEntry < fortySecondEntry :=
  Relabel.lower (Nat.le_trans (by decide : 4 ≤ 256) fortyFirstLarge)
end PlotScale

theorem fortySecondWins : fortyFirstEntry < fortySecondEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyFirstLarge)) PlotScale.fortySecondJump

end
end TreeColors

/- ColorIdentity.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Identity

inductive Tag
  | work (k : Nat)
  | ready | sweep | halt
open Tag
abbrev Word := List Nat
abbrev Item := Tag × Word × Word
abbrev Equation := Item × Item
abbrev Book := List Equation

def put (a b : Word) (x : Item) : Item :=
  (x.1,x.2.1 ++ a,x.2.2 ++ b)

def degree (x : Item) := x.2.1.length + 1 + x.2.2.length

def Apply (D : Book) (s t : Item) :=
  ∃ e ∈ D, ∃ a b, put a b e.1 = s ∧ put a b e.2 = t

abbrev Form := (Item → Int) → Int
def diff (s t : Item) : Form := fun f => f s - f t

/-- Integer linear combinations of contextual equations. -/
inductive Makes (D : Book) (b : Nat) : Form → Prop
  | zero : Makes D b (fun _ => 0)
  | atom {s t} : Apply D s t → degree s ≤ b → degree t ≤ b → Makes D b (diff s t)
  | lin {u v} (c : Int) : Makes D b u → Makes D b v → Makes D b (fun f => c*u f + v f)

def Small (n : Nat) (x : Item) :=
  x.1 ∈ ready :: sweep :: halt :: (List.range (2*n+1)).map work ∧
  ∀ a ∈ [x.2.1,x.2.2], a.length ≤ n+2 ∧ ∀ i ∈ a, i ≤ 2*n+1

def Fits (n) (D : Book) (p : Equation) :=
  D.length ≤ 6*n+4 ∧ ∀ e ∈ p::D, Small n e.1 ∧ Small n e.2

def First (n) (D : Book) (p : Equation) (b) :=
  Fits n D p ∧ Makes D b (diff p.1 p.2) ∧
    ∀ i, Makes D i (diff p.1 p.2) → b ≤ i

def width (n) := peak (fun b => ∃ D p, First n D p b)

end Identity

def fortyThirdEntry := Identity.width fortySecondEntry

namespace Identity
open Tag Rewrite
variable {D : Book} {s t : Item} {b : Nat}

theorem Makes.up {u} (m : Makes D b u) {r} (h : b ≤ r) : Makes D r u := by
  induction m with
  | zero => exact .zero
  | atom a i j => exact .atom a (Nat.le_trans i h) (Nat.le_trans j h)
  | lin c _ _ a d => exact .lin c a d

theorem telescope {k} (p : Path (Apply D) k s t) :
    ∃ b, Makes D b (diff s t) := by
  induction p with
  | stay =>
    have h (x) : diff x x = (fun _ => 0) := by funext;simp [diff]
    rw [h];exact ⟨0,.zero⟩
  | @via k a c z v _ ih =>
    obtain ⟨r,u⟩ := ih
    let m := degree a + degree c + r
    have g : Makes D m (diff a c) := .atom v (by unfold m;omega) (by unfold m;omega)
    have e : diff a z = (fun f => 1*diff a c f + diff c z f) := by
      funext f;unfold diff;omega
    rw [e]
    exact ⟨m,.lin 1 g (u.up (by unfold m;omega))⟩

theorem minimal {n p} (h : Fits n D p) (w : ∃ b, Makes D b (diff p.1 p.2)) :
    ∃ b, First n D p b := by
  obtain ⟨b,a,z⟩ := naturalsLeast _ w
  exact ⟨b,h,a,z⟩

theorem exactWidth (n) : Peak (fun b => ∃ D p, First n D p b) (width n) := by
  let A := ready :: sweep :: halt :: (List.range (2*n+1)).map work
  let W := words (List.range (2*n+2)) (n+2)
  let L := A.flatMap (fun t => (Duet.pairs W).map (Prod.mk t))
  let E := Duet.pairs L
  have a (x) (h : Small n x) : x ∈ L := by
    have w (u) (m : u ∈ [x.2.1,x.2.2]) : u ∈ W :=
      wordsMem (h.2 u m).1 (fun i p => List.mem_range.mpr (Nat.lt_succ_of_le ((h.2 u m).2 i p)))
    exact List.mem_flatMap.mpr ⟨_,h.1,List.mem_map.mpr
      ⟨_,Duet.pair (w x.2.1 (by simp)) (w x.2.2 (by simp)),rfl⟩⟩
  let S := words E (6*n+4)
  let P := S.flatMap fun D => E.map (Prod.mk D)
  obtain ⟨m,r⟩ := Machine.boundOn P (fun x => First n x.1 x.2)
    (fun _ _ _ g h => Nat.le_antisymm (g.2.2 _ h.2.1) (h.2.2 _ g.2.1))
  apply hasPeak (b:=m)
  · rintro t ⟨D,p,v⟩
    have y (e) (h : e ∈ p::D) : e ∈ E :=
      Duet.pair (a _ (v.1.2 e h).1) (a _ (v.1.2 e h).2)
    exact r (D,p) (List.mem_flatMap.mpr ⟨D,wordsMem v.1.1 (fun _ u =>
      y _ (List.mem_cons_of_mem _ u)),List.mem_map.mpr ⟨p,y p List.mem_cons_self,rfl⟩⟩) t v
  let u : Item := (ready,[],[])
  have z : Fits n [] (u,u) := by simp [Fits,Small,u]
  obtain ⟨b,t⟩ := minimal z (telescope (.stay (a:=u)))
  exact ⟨b,_,_,t⟩

end Identity

end
end TreeColors

/- ColorEquation.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Identity
open Rewrite

def narrow (D : Book) (b : Nat) (x y : Item) :=
  Apply D x y ∧ degree x ≤ b ∧ degree y ≤ b

def near (D : Book) (b : Nat) (x y : Item) :=
  ∃ k, Path (Both (narrow D b)) k x y

variable {b : Nat} {D : Book} {x y z : Item}

theorem eye {L} (p : Makes D b L) (f)
    (h : ∀ x y, narrow D b x y → f x = f y) : L f = 0 := by
  induction p with
  | zero => rfl
  | atom a u v => simp [diff,h _ _ ⟨a,u,v⟩]
  | lin c _ _ r t => simp [r,t]

theorem splice (a : narrow D b x y) : near D b x z ↔ near D b y z :=
  ⟨fun ⟨_,p⟩ => ⟨_,.via (.inr a) p⟩,fun ⟨_,p⟩ => ⟨_,.via (.inl a) p⟩⟩

theorem equivalence : Makes D b (diff x z) ↔ near D b x z := by
  constructor
  · intro h
    let f (a) : Int := if near D b a z then 1 else 0
    have u : near D b z z := ⟨0,.stay⟩
    have t := eye h f (by intro a d e;simp only [f,splice e])
    apply Classical.byContradiction
    intro v
    simp [diff,f,u,v] at t
  rintro ⟨_,p⟩
  induction p with
  | stay =>
    have u (a) : diff a a = (fun _ => 0) := by funext;simp [diff]
    rw [u];exact .zero
  | @via k a r t g _ ih =>
    rcases g with ⟨h,u,v⟩|⟨h,u,v⟩
    · have e : diff a t = (fun f => 1*diff a r f + diff r t f) := by
        funext;unfold diff;omega
      rw [e];exact .lin 1 (.atom h u v) ih
    have e : diff a t = (fun f => (-1)*diff r a f + diff r t f) := by
      funext;unfold diff;omega
    rw [e];exact .lin (-1) (.atom h u v) ih

theorem directed (d : Deterministic (Apply D)) (e : Terminal (Apply D) z)
    (h : Makes D b (diff x z)) : ∃ k, Path (narrow D b) k x z := by
  obtain ⟨_,p⟩ := equivalence.mp h
  clear h
  induction p with
  | stay => exact ⟨_,.stay⟩
  | via a _ ih =>
    obtain ⟨_,t⟩ := ih e
    rcases a with v|v
    · exact ⟨_,.via v t⟩
    cases t with
    | stay => exact False.elim (e _ v.1)
    | via s g =>
      obtain rfl := d v.1 s.1
      exact ⟨_,g⟩

theorem toll (d : Deterministic (Apply D)) (e : Terminal (Apply D) z)
    {k} (p : Path (Apply D) k x y) (q : ∃ a, Apply D y a)
    (h : Makes D b (diff x z)) : degree y ≤ b := by
  obtain ⟨j,v⟩ := directed d e h
  clear h
  induction p generalizing j with
  | stay =>
    cases v with
    | stay => exact False.elim (e _ (choose_spec q))
    | via s _ => exact s.2.1
  | via a _ ih =>
    cases v with
    | stay => exact False.elim (e _ a)
    | via s g =>
      obtain rfl := d a s.1
      exact ih q _ g

end Identity

end
end TreeColors

/- ColorBook.lean -/
namespace TreeColors
noncomputable section
namespace Identity
open Tag Rewrite

def basics : Book :=
  [((work 0,[],[]),(ready,[],[0])),
   ((ready,[0],[]),(sweep,[],[])),
   ((sweep,[],[0]),(sweep,[],[])),
   ((sweep,[],[1]),(halt,[],[]))]

def stage (k : Nat) : Book :=
  [((work (k+1),[],[0]),(work (k+1),[k+1],[])),
   ((work (k+1),[],[1]),(work k,[],[0,1])),
   ((ready,[k+1],[]),(work k,[],[]))]

def program (n) := basics ++ (List.range (2*n)).flatMap stage

def advance : Item → Option Item
  | (work 0,a,b) => some (ready,a,0::b)
  | (work (k+1),a,0::b) => some (work (k+1),(k+1)::a,b)
  | (work (k+1),a,1::b) => some (work k,a,0::1::b)
  | (ready,0::a,b) => some (sweep,a,b)
  | (ready,(k+1)::a,b) => some (work k,a,b)
  | (sweep,a,0::b) => some (sweep,a,b)
  | (sweep,a,1::b) => some (halt,a,b)
  | _ => none

theorem sim {n s t} (h : Apply (program n) s t) : advance s = some t := by
  obtain ⟨e,l,a,b,rfl,rfl⟩ := h
  rcases List.mem_append.mp l with z|z
  · simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨k,_,p⟩ := List.mem_flatMap.mp z
  simp only [stage,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl <;> rfl

theorem deterministic (n) : Deterministic (Apply (program n)) :=
  fun a b => Option.some.inj ((sim a).symm.trans (sim b))

def final : Item := (halt,[],[])

theorem finished (n) : Terminal (Apply (program n)) final := by
  intro t h
  have : none = some t := sim h
  contradiction

def data (j) := List.replicate j 0 ++ [1]
def start (n : Nat) : Item := (work (2*n),[0],data n)
def Full (n) := (start n,final)

theorem basicOK (n) : ∀ e ∈ basics, Small n e.1 ∧ Small n e.2 := by
  intro e l
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl|rfl <;> simp [Small] <;> omega

theorem stageOK {n k} (h : k < 2*n) : ∀ e ∈ stage k, Small n e.1 ∧ Small n e.2 := by
  intro e l
  simp only [stage,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl <;> simp [Small] <;> omega

theorem budget (n) : Fits n (program n) (Full n) := by
  constructor
  · have z (l : List Nat) : (l.flatMap stage).length = 3*l.length := by
      induction l with
      | nil => rfl
      | cons k l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
                       simp [stage,Nat.mul_succ,Nat.add_comm]
    rw [program,List.length_append,z,List.length_range]
    simp [basics];omega
  intro e l
  rcases List.mem_cons.mp l with rfl|p
  · simp [Small,Full,start,final,data]
    all_goals try omega
  rcases List.mem_append.mp p with a|a
  · exact basicOK _ _ a
  obtain ⟨k,r,t⟩ := List.mem_flatMap.mp a
  exact stageOK (List.mem_range.mp r) _ t

end Identity

end
end TreeColors

/- ColorDegree.lean -/
namespace TreeColors
noncomputable section
namespace Identity
open Tag Rewrite Cells

def Goes (n) (x y) := ∃ k, Path (Apply (program n)) k x y
variable {n k : Nat} {a b c : Item}

theorem Goes.thenGo (p : Goes n a b) (q : Goes n b c) : Goes n a c := by
  obtain ⟨_,u⟩ := p
  obtain ⟨_,v⟩ := q
  exact ⟨_,chain u v⟩

theorem single (e) (h : e ∈ program n) (u v) :
    Goes n (put u v e.1) (put u v e.2) :=
  ⟨1,.via ⟨e,h,_,_,rfl,rfl⟩ .stay⟩

theorem aux (l : k < 2*n) (e) (h : e ∈ stage k) (u v) :
    Goes n (put u v e.1) (put u v e.2) :=
  single e (List.mem_append.mpr (.inr
    (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr l,h⟩))) u v

theorem full (h : k ≤ 2*n) (s : Word) (j) :
    Goes n (work k,s,data j) (ready,s,data (ack k j)) := by
  induction k generalizing j s with
  | zero =>
    rw [ack,show data (j+1) = 0 :: data j by simp [data,List.replicate_succ]]
    exact single ((work 0,[],[]),(ready,[],[0])) (List.mem_append_left _
      List.mem_cons_self) s (data j)
  | succ k ih =>
    induction j generalizing s with
    | zero =>
      exact Goes.thenGo (aux h ((work (k+1),[],[1]),(work k,[],[0,1]))
        (by simp [stage]) s []) (ih (by omega) s 1)
    | succ j r =>
      rw [show data (j+1) = 0 :: data j by simp [data,List.replicate_succ]]
      have g := aux h ((work (k+1),[],[0]),(work (k+1),[k+1],[]))
        (by simp [stage]) s (data j)
      have t := aux h ((ready,[k+1],[]),(work k,[],[]))
        (by simp [stage]) s (data (ack (k+1) j))
      exact g.thenGo ((r ((k+1)::s)).thenGo (t.thenGo (ih (by omega) _ _)))

theorem erase (n j) : Goes n (sweep,[],data j) final := by
  induction j with
  | zero =>
    exact single ((sweep,[],[1]),(halt,[],[])) (List.mem_append_left _
      (by simp [basics])) [] []
  | succ j ih =>
    rw [show data (j+1) = 0 :: data j by simp [data,List.replicate_succ]]
    exact (single ((sweep,[],[0]),(sweep,[],[])) (List.mem_append_left _
      (by simp [basics])) [] (data j)).thenGo ih

theorem invoice (n : Nat) : ack (2*n) n + 3 ≤ width n := by
  let y : Item := (ready,[0],data (ack (2*n) n))
  let z : Item := (sweep,[],data (ack (2*n) n))
  obtain ⟨j,p⟩ := (show Goes n (start n) y from full (Nat.le_refl _) _ _)
  have e : Apply (program n) y z :=
    ⟨((ready,[0],[]),(sweep,[],[])),List.mem_append_left _ (by simp [basics]),
      [],data (ack (2*n) n),rfl,rfl⟩
  obtain ⟨i,a⟩ := erase n (ack (2*n) n)
  obtain ⟨b,m⟩ := minimal (budget n) (telescope (chain p (.via e a)))
  have l := toll (deterministic n) (finished n) p ⟨_,e⟩ m.2.1
  have r := (exactWidth n).2 b ⟨_,_,m⟩
  simp [degree,y,data] at l
  omega

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < width n := by
  have e := invoice n
  have a := Cells.fast n n
  have r := Reactor.payoff h
  omega

end Identity

theorem fortySecondLarge : 256 ≤ fortySecondEntry :=
  Nat.le_trans fortyFirstLarge (Nat.le_of_lt fortySecondWins)

namespace PlotScale
theorem fortyThirdJump : unit fortySecondEntry < fortyThirdEntry :=
  Identity.lower (Nat.le_trans (by decide : 4 ≤ 256) fortySecondLarge)
end PlotScale

theorem fortyThirdWins : fortySecondEntry < fortyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortySecondLarge)) PlotScale.fortyThirdJump

end
end TreeColors

/- ColorIntervals.lean -/
namespace TreeColors
noncomputable section
namespace Intervals

abbrev Bits := List Bool
abbrev Rel := Bits → Bits → Prop

def answer (R : Rel) (x y : Bits) :=
  ∀ l a r, x = l ++ a::r →
    ∃ u v, y = u ++ a::v ∧ R l u ∧ R r v

def same : Nat → Rel
  | 0 => fun _ _ => True
  | k+1 => fun x y => answer (same k) x y ∧ answer (same k) y x

def pad (x : Bits) : Query.Tape := fun i => x.getD i false

def Enough (n k) := ∀ f, Suite.Allowed n f →
  ∀ x y, same k x y → f (pad x) = f (pad y)

def depth (n) := minimum (Enough n)

end Intervals

def fortyFourthEntry := Intervals.depth fortyThirdEntry

namespace Intervals

theorem reflexive (k) (x) : same k x x := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    have h : answer (same k) x x := fun l b r e => ⟨l,r,e,ih _,ih _⟩
    exact ⟨h,h⟩

def Close (k a b : Nat) := a = b ∨ 2^k ≤ a+1 ∧ 2^k ≤ b+1

theorem cut {w : Bits} {i} (h : i < w.length) :
    ∃ l a r, w = l ++ a::r ∧ l.length = i := by
  refine ⟨w.take i,w[i],w.drop (i+1),?_,by rw [List.length_take,Nat.min_eq_left (by omega)]⟩
  rw [← List.drop_eq_getElem_cons h,List.take_append_drop]

theorem shortLength {k} (ih : ∀ x y, same k x y → Close k x.length y.length)
    {x y : Bits} (e : answer (same k) x y)
    (l : y.length < x.length) : 2^(k+1) ≤ y.length+1 := by
  let i := min (2^k-1) y.length
  have t : 0 < 2^k := Nat.pow_pos (by decide)
  obtain ⟨u,a,v,h,g⟩ := cut (w:=x) (i:=i) (by unfold i;omega)
  obtain ⟨r,s,b,c,d⟩ := e _ _ _ h
  have p := ih _ _ c
  have q := ih _ _ d
  unfold Close at p q
  have X := congrArg List.length h
  have Y := congrArg List.length b
  simp only [List.length_append,List.length_cons] at X Y
  unfold i at g
  rw [Nat.pow_succ]
  omega

theorem lengths (k x y) (e : same k x y) : Close k x.length y.length := by
  induction k generalizing x y with
  | zero => exact .inr ⟨Nat.succ_pos _,Nat.succ_pos _⟩
  | succ k ih =>
    rcases Nat.lt_trichotomy x.length y.length with t|t|t
    · have h := shortLength ih e.2 t
      exact .inr ⟨h,by omega⟩
    · exact .inl t
    have h := shortLength ih e.1 t
    exact .inr ⟨by omega,h⟩

theorem spot {k x y i} (u : answer (same k) x y) (h : i < x.length)
    (l : i+1 < 2^k) : x[i]? = y[i]? := by
  obtain ⟨p,a,q,z,t⟩ := cut h
  obtain ⟨r,s,b,v,_⟩ := u _ _ _ z
  have m := lengths _ _ _ v
  unfold Close at m
  have w : r.length = i := by omega
  rw [z,b,List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  simp [w,t]

theorem common {k x y} (u : same (k+1) x y) :
    Agree (2^k-1) (pad x) (pad y) := by
  intro i l
  simp only [pad,List.getD_eq_getElem?_getD]
  by_cases b : i < x.length
  · rw [spot u.1 b (by omega)]
  by_cases a : i < y.length
  · rw [spot u.2 a (by omega)]
  simp [List.getElem?_eq_none (Nat.le_of_not_gt b),List.getElem?_eq_none (Nat.le_of_not_gt a)]

theorem upper {n k} (h : Suite.horizon n < 2^k) : Enough n (k+1) := by
  intro f g x y e
  exact Suite.universal n _ g _ _ (fun i l => common e i (by omega))

theorem optimum (n) : Enough n (depth n) ∧ ∀ k, Enough n k → depth n ≤ k :=
  minimumSpec (P:=Enough n) ⟨_,upper (k:=Suite.horizon n) Nat.lt_two_pow_self⟩

end Intervals

end
end TreeColors

/- ColorUnary.lean -/
namespace TreeColors
noncomputable section
namespace Intervals

def strip (n) := List.replicate n false

theorem stripSplit (a b : Nat) : strip (a+1+b) = strip a ++ false::strip b := by
  apply Eq.symm
  apply List.eq_replicate_iff.mpr
  constructor
  · simp [strip];omega
  intro x u
  simp only [strip,List.mem_append,List.mem_replicate,List.mem_cons] at u
  grind

theorem partition {k i j m} (h : 2^(k+1) ≤ i+1+j+1) (v : 2^(k+1) ≤ m+1) :
    ∃ p q, m = p+1+q ∧ Close k i p ∧ Close k j q := by
  rw [Nat.pow_succ] at h v
  have z : 0 < 2^k := Nat.pow_pos (by decide)
  by_cases a : i+1 < 2^k
  · refine ⟨i,m-(i+1),by omega,.inl rfl,.inr ?_⟩
    omega
  by_cases b : j+1 < 2^k
  · refine ⟨m-(j+1),j,by omega,.inr ?_,.inl rfl⟩
    omega
  exact ⟨2^k-1,m-2^k,by omega,.inr (by omega),.inr (by omega)⟩

theorem half {k}
    (ih : ∀ i j, Close k i j → same k (strip i) (strip j)) {n m}
    (u : 2^(k+1) ≤ n+1) (v : 2^(k+1) ≤ m+1) :
    answer (same k) (strip n) (strip m) := by
  intro l a r e
  have w := List.eq_replicate_iff.mp e.symm
  have t : n = l.length+1+r.length := by
    have h := w.1
    rw [List.length_append,List.length_cons] at h
    omega
  have i : l = strip l.length :=
    List.eq_replicate_iff.mpr ⟨rfl,fun x z => w.2 x (List.mem_append_left _ z)⟩
  have j : r = strip r.length :=
    List.eq_replicate_iff.mpr ⟨rfl,fun x z => w.2 x (List.mem_append_right _
      (List.mem_cons_of_mem _ z))⟩
  have d : a = false := w.2 _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨p,q,c,b,g⟩ := partition (i:=l.length) (j:=r.length) (by omega) v
  exact ⟨strip p,strip q,by rw [d,c,stripSplit],by rw [i];exact ih _ _ b,by rw [j];exact ih _ _ g⟩

theorem unary (k i j) (a : Close k i j) : same k (strip i) (strip j) := by
  induction k generalizing i j with
  | zero => trivial
  | succ k ih =>
    rcases a with rfl|⟨u,v⟩
    · exact reflexive _ _
    exact ⟨half ih u v,half ih v u⟩

theorem threshold (k i j) : same k (strip i) (strip j) ↔ Close k i j := by
  refine ⟨fun u => ?_,unary k i j⟩
  simpa only [strip,List.length_replicate] using lengths _ _ _ u

theorem weaken {x y k} (e : same (k+1) x y) : same k x y := by
  induction k generalizing x y with
  | zero => trivial
  | succ k ih =>
    have u {a b} (p : answer (same (k+1)) a b) : answer (same k) a b := by
      intro l a r e
      obtain ⟨u,v,t,x,y⟩ := p _ _ _ e
      exact ⟨u,v,t,ih x,ih y⟩
    exact ⟨u e.1,u e.2⟩

theorem snocHalf {k} (b : Bool)
    (ih : ∀ x y, same k x y → same k (x++[b]) (y++[b])) {x y : Bits}
    (t : same (k+1) x y) : answer (same k) (x++[b]) (y++[b]) := by
  intro l a r e
  have last (h : x = l) (v : [b] = a::r) :
      ∃ u w, y++[b] = u++a::w ∧ same k l u ∧ same k r w := by
    obtain ⟨rfl,rfl⟩ := List.cons.inj v
    exact ⟨y,[],rfl,h ▸ weaken t,reflexive ..⟩
  rcases List.append_eq_append_iff.mp e with ⟨u,s,p⟩|⟨u,s,p⟩
  · have z := congrArg List.length p
    simp only [List.length_cons,List.length_nil,List.length_append] at z
    obtain rfl : u = [] := List.length_eq_zero_iff.mp (by omega)
    exact last (by simpa using s.symm) p
  rcases List.append_eq_cons_iff.mp p.symm with ⟨rfl,v⟩|⟨w,rfl,rfl⟩
  · exact last (by simpa using s) v
  obtain ⟨u,v,p,e,g⟩ := t.1 _ _ _ s
  exact ⟨u,v++[b],by simp [p],e,ih _ _ g⟩

theorem snoc (b) (k) (x y : Bits) (t : same k x y) : same k (x++[b]) (y++[b]) := by
  induction k generalizing x y with
  | zero => trivial
  | succ k ih => exact ⟨snocHalf b ih t,snocHalf b ih ⟨t.2,t.1⟩⟩

end Intervals

end
end TreeColors

/- ColorPointer.lean -/
namespace TreeColors
noncomputable section
namespace Intervals
open PlotScale

theorem onePow (x : Nat) : arrows 2 1 x = 2^x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    change 2 * arrows 2 1 x = _
    rw [ih,Nat.pow_succ,Nat.mul_comm]

theorem doubleNext {x y : Nat} (a : 4 ≤ x) (b : x < y) : 2^unit x ≤ unit y := by
  have u : 2 ≤ x := by omega
  have c : 2 ≤ x+1 := by omega
  apply Nat.le_trans _ (monotone (x:=x+1) (by omega) b)
  rw [← onePow]
  have h : unit x ≤ arrows (x+1) (x-2+1) x :=
    Nat.le_trans (bases u (Nat.le_succ x) _ x x (Nat.le_refl x)) (level c _)
  have p := bases c (Nat.le_refl _) (x-2) _ _ h
  have q := Nat.le_trans (bases (by decide : 2 ≤ 2) c 1 (unit x) _ (Nat.le_refl _))
    (levels c (by omega : 1 ≤ x-2) _)
  apply Nat.le_trans q
  unfold unit
  rw [show x+1-2 = x-2+1 by omega]
  exact p

theorem exponential {x y} (a : 4 ≤ x) (b : x < y) (k) :
    2^(repeatOp unit (k+1) x) ≤ repeatOp unit (k+1) y := by
  induction k with
  | zero => exact doubleNext a b
  | succ k ih =>
    exact doubleNext (iterBound a _) (Nat.lt_of_lt_of_le Nat.lt_two_pow_self ih)

def marked (j) := strip j ++ [true]

theorem landmark (i j) : pad (marked j) i = true ↔ i = j := by
  simp only [pad,marked,strip,List.getD_eq_getElem?_getD]
  by_cases g : i < j
  · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate,ite_eq_left g]
    simp;omega
  rw [List.getElem?_append_right (by simp;omega),List.length_replicate]
  cases t : i-j with
  | zero => simp;omega
  | succ k => simp;omega

theorem seen (m i j) :
    Scan.seen (pad (marked j)) i m = true ↔ i ≤ j ∧ j < i+m := by
  induction m generalizing i with
  | zero => simp [Scan.seen]
  | succ m ih =>
    rw [Scan.seen,Bool.or_eq_true,landmark,ih];omega

theorem obstruction {n s} (h : Suite.Allowed n (fun x => Scan.seen x 0 (s+1))) :
    s+1 < 2^(depth n) := by
  apply Nat.lt_of_not_ge
  intro e
  have a := unary (depth n) s (s+1) (.inr ⟨e,by omega⟩)
  have g := (optimum n).1 _ h _ _ (snoc true _ _ _ a)
  have u := (seen (s+1) 0 s).mpr (by omega)
  have v := (seen (s+1) 0 (s+1)).mp (g ▸ u)
  omega

theorem lower {n : Nat} (h : 64 ≤ n) :
    repeatOp unit (Machine.best n) n < depth n := by
  obtain ⟨p,e,l,b⟩ := (Machine.bestSpec (by omega : 2 ≤ n)).1
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have t := obstruction (n:=n) (s:=repeatOp unit (Machine.best n) (Machine.best n)+1)
    ⟨Scan.device p e,⟨l,Nat.le_trans Scan.overhead h⟩,Scan.window (by omega) b⟩
  have z : 2^(repeatOp unit (Machine.best n) n) ≤
      repeatOp unit (Machine.best n) (Machine.best n) := by
    have a := exponential (by omega : 4 ≤ n) g (Machine.best n-1)
    rwa [show Machine.best n-1+1 = Machine.best n by omega] at a
  apply Nat.lt_of_not_ge
  intro w
  have := Nat.pow_le_pow_right (by decide : 0 < 2) w
  omega

end Intervals

theorem fortyThirdLarge : 256 ≤ fortyThirdEntry :=
  Nat.le_trans fortySecondLarge (Nat.le_of_lt fortyThirdWins)

namespace PlotScale
theorem fortyFourthJump : repeatOp unit (Machine.best fortyThirdEntry) fortyThirdEntry < fortyFourthEntry :=
  Intervals.lower (Nat.le_trans (by decide : 64 ≤ 256) fortyThirdLarge)
end PlotScale

theorem fortyFourthWins : fortyThirdEntry < fortyFourthEntry := by
  have h := fortyThirdLarge
  have b : fortyThirdEntry < Machine.best fortyThirdEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fortyThirdEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fortyThirdEntry))
    PlotScale.fortyFourthJump

end
end TreeColors

/- ColorReceipts.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Receipts
open Query Suite

abbrev Test := Tape → Prop
abbrev Box := Test × Test
abbrev Family := List Box

def hits : Nat → Tape → Tape → Nat
  | 0,_,_ => 0
  | k+1,x,y => (x 0 && y 0).toNat + hits k (fun i => x (i+1)) (fun i => y (i+1))

def accepts (B : Box) (x y : Tape) := B.1 x ∧ B.2 y
def safe (k : Nat) (B : Box) := ∀ x y, accepts B x y → hits k x y ≠ 1

def cover (k : Nat) (l : Family) :=
  (∀ B ∈ l, safe k B) ∧ ∀ x y, hits k x y = 0 → ∃ B ∈ l, accepts B x y

def cost (k) := minimum (fun r => ∃ l, cover k l ∧ l.length = r)

end Receipts

def fortyFifthEntry := Receipts.cost (Reactor.total fortyFourthEntry)

namespace Receipts
open Query Suite

theorem equal {m x y} (h : Agree m x y) (z) : hits m x z = hits m y z := by
  induction m generalizing x y z with
  | zero => rfl
  | succ m ih =>
    rw [hits,hits,h 0 (by omega)]
    exact congrArg (_ + ·) (ih (fun i v => h _ (by omega)) _)

def rows (m : Nat) (u : Tape) : Box := (fun x => Agree m x u,fun y => hits m u y = 0)

theorem trivialCover (m) : cover m ((inputs m).map (rows m)) := by
  constructor
  · intro B e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
    rintro u v ⟨h,g⟩
    rw [equal h v,g];decide
  intro x y h
  obtain ⟨u,v,e⟩ := sampleOf m x
  exact ⟨rows m u,List.mem_map_of_mem v,e,(equal e y).symm.trans h⟩

theorem optimum (m) : (∃ l, cover m l ∧ l.length = cost m) ∧ cost m ≤ 2^m := by
  have v : ∃ l, cover m l ∧ l.length = 2^m :=
    ⟨_,trivialCover m,by simp [Suite.length]⟩
  have e := minimumSpec (P:=fun r => ∃ l, cover m l ∧ l.length = r) ⟨_,v⟩
  exact ⟨e.1,e.2 _ v⟩

abbrev Count := Tape → Tape → Nat
def cut (a b : Bool) (f : Count) : Count :=
  fun x y => f (front a x) (front b y)

def mass : Nat → Count → Nat
  | 0,f => f Blank Blank
  | k+1,f => mass k (cut false false f) + mass k (cut false true f) +
      mass k (cut true false f)

def weight (B : Box) : Count := fun x y => if accepts B x y then 1 else 0

theorem prepend (m x y a b) :
    hits (m+1) (front a x) (front b y) = (a && b).toNat + hits m x y := rfl

theorem monotone (m) {f g : Count} (u : ∀ x y, hits m x y = 0 → f x y ≤ g x y) :
    mass m f ≤ mass m g := by
  induction m generalizing f g with
  | zero => exact u _ _ rfl
  | succ m ih =>
    have t (a b) (h : (a && b) = false) : mass m (cut a b f) ≤ mass m (cut a b g) :=
      ih (fun x y e => u _ _ (by rw [prepend,e,h];rfl))
    rw [mass,mass]
    exact Nat.add_le_add (Nat.add_le_add (t _ _ rfl) (t _ _ rfl)) (t _ _ rfl)

theorem plus (m) (f g : Count) :
    mass m (fun x y => f x y + g x y) = mass m f + mass m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    have t (a b) : mass m (cut a b (fun x y => f x y + g x y)) =
        mass m (cut a b f) + mass m (cut a b g) := ih _ _
    simp only [mass,t];omega

theorem constant (m t) : mass m (fun _ _ => t) = 3^m*t := by
  induction m with
  | zero => exact (Nat.one_mul t).symm
  | succ m ih =>
    rw [mass,Nat.pow_succ]
    unfold cut
    rw [ih]
    grind

def either (p : Test) : Test := fun x => p (front false x) ∨ p (front true x)
def left (B : Box) : Box := (either B.1, B.2 ∘ front false)
def right (B : Box) : Box := (B.1 ∘ front false, either B.2)

theorem both {m B} (s : safe (m+1) B) : safe m (left B) ∧ safe m (right B) := by
  constructor
  · rintro x y ⟨a,b⟩ e
    rcases a with u|u
    · exact s _ _ ⟨u,b⟩ (by rw [prepend,e];rfl)
    exact s _ _ ⟨u,b⟩ (by rw [prepend,e];rfl)
  rintro x y ⟨a,b⟩ e
  rcases b with u|u
  · exact s _ _ ⟨a,u⟩ (by rw [prepend,e];rfl)
  exact s _ _ ⟨a,u⟩ (by rw [prepend,e];rfl)

end Receipts

end
end TreeColors

/- ColorCapacity.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Receipts
open Query Suite

theorem split {m B} (u : safe (m+1) B) :
    mass (m+1) (weight B) ≤ mass m (weight (left B)) + mass m (weight (right B)) := by
  rw [mass,← plus,← plus,← plus]
  apply monotone
  intro x y h
  have d : ¬(B.1 (front true x) ∧ B.2 (front true y)) :=
    fun p => u _ _ p (by rw [prepend,h];rfl)
  simp only [cut,weight,accepts,left,right,either,Function.comp_apply]
  grind

theorem capacity {m B} (h : safe m B) : mass m (weight B) ≤ 2^m := by
  induction m generalizing B with
  | zero => simp [mass,weight];split <;> decide
  | succ m ih =>
    have t := both h
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.le_trans (split h) (Nat.add_le_add (ih t.1) (ih t.2))

def many : Family → Count
  | [] => fun _ _ => 0
  | b::l => fun x y => weight b x y + many l x y

theorem included {B L x y} (h : B ∈ L) (a : accepts B x y) : 1 ≤ many L x y := by
  induction L with
  | nil => contradiction
  | cons b l ih =>
    rw [many]
    rcases List.mem_cons.mp h with rfl|p
    · simp [weight,a]
    exact Nat.le_trans (ih p) (Nat.le_add_left ..)

theorem cap {m} {l : Family} (h : ∀ B ∈ l, safe m B) :
    mass m (many l) ≤ l.length * 2^m := by
  induction l with
  | nil => simp [many,constant]
  | cons B l ih =>
    obtain ⟨g,u⟩ := List.forall_mem_cons.mp h
    rw [show many (B::l) = fun x y => weight B x y + many l x y from rfl,
      plus,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih u) (capacity g)

theorem ratio (m) : 3^m ≤ cost m * 2^m := by
  obtain ⟨l,⟨h,t⟩,e⟩ := (optimum m).1
  have v : mass m (fun _ _ => 1) ≤ mass m (many l) := by
    apply monotone
    intro x y g
    obtain ⟨B,u,a⟩ := t x y g
    exact included u a
  rw [constant,Nat.mul_one] at v
  rw [← e]
  exact Nat.le_trans v (cap h)

theorem scaled (m) : 2^(m/2) * 2^m ≤ 3^m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      rw [show (k+2)/2 = k/2+1 by omega, Nat.pow_succ, Nat.pow_add, Nat.pow_add 3]
      have v := Nat.mul_le_mul (ih k (by omega)) (by decide : 2 * 2^2 ≤ 3^2)
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) v

theorem manyNeeded (m) : 2^(m/2) ≤ cost m :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (scaled m) (ratio m)) (Nat.pow_pos (by decide))

theorem linear (m) : m * 2^m < 3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      have a : (k+2+1)*2 ≤ (k+2)*3 := by omega
      rw [Nat.pow_succ,Nat.pow_succ 3]
      have t := Nat.mul_le_mul_right (2^(k+2)) a
      have v := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 3)
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) t)
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) v)

theorem bill (m) : m < cost m :=
  Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (linear m) (ratio m))

end Receipts

theorem fortyFourthLarge : 256 ≤ fortyFourthEntry :=
  Nat.le_trans fortyThirdLarge (Nat.le_of_lt fortyFourthWins)

namespace PlotScale
theorem fortyFifthJump : unit fortyFourthEntry < fortyFifthEntry :=
  Nat.lt_trans (Reactor.lower (Nat.le_trans (by decide : 4 ≤ 256) fortyFourthLarge))
    (Receipts.bill _)
end PlotScale

theorem fortyFifthWins : fortyFourthEntry < fortyFifthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyFourthLarge)) PlotScale.fortyFifthJump

end
end TreeColors

/- ColorMassive.lean -/
namespace TreeColors
noncomputable section
namespace Receipts
open Vectors

theorem ample {n} (h : 4 ≤ n) : 4*PlotScale.unit n ≤ finish n n := by
  let r := n-3
  let t := repeatOp (finish (0+r+2)) n n
  have p : arrows n (r+1) n ≤ t :=
    compareRepeats (grows (0+r)) (scale h r 0) (by omega : 1 ≤ n) (Nat.le_refl n) n
  have q : n ≤ t := longer (grows (0+r)) _ (Nat.zero_le _)
  have e : 4 ≤ t := Nat.le_trans h q
  have u : 4*t ≤ finish (0+r+3) n := by
    rw [finish]
    exact Nat.le_trans (Nat.mul_le_mul_right t e) (Nat.le_trans (squareBound t e) (grows (0+r) t))
  rw [show 0+r+3=n by unfold r; omega] at u
  rw [show r+1=n-2 by unfold r; omega] at p
  exact Nat.le_trans (Nat.mul_le_mul_left 4 p) u

theorem immense {n} (h : 4 ≤ n) : PlotScale.unit n < Reactor.total n / 2 := by
  obtain ⟨m,t⟩ := Reactor.full n (Nat.le_refl n) n Reactor.noneLeft
  have g : m < Reactor.total n := Census.more (Reactor.finite n) (Reactor.stops n _ _ _) t
  have v := Reactor.output t
  simp only [Reactor.stores,Nat.add_zero] at v
  have b := ample h
  have e := PlotScale.rise h
  omega

theorem bits {n} (h : 4 ≤ n) : 2^PlotScale.unit n < cost (Reactor.total n) :=
  Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2) (immense h)) (manyNeeded _)

end Receipts

theorem fortyFifthBits : 2^PlotScale.unit fortyFourthEntry < fortyFifthEntry :=
  Receipts.bits (Nat.le_trans (by decide) fortyFourthLarge)

end
end TreeColors

/- ColorSand.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Sand

abbrev Log := Int → Nat
def zero : Log := fun _ => 0
def add (u : Log) (i : Int) : Log := fun j => if j = i then u j + 1 else u j
def hot (m : Nat) (u : Log) (i : Int) :=
  2*u i + 2 ≤ (if i = 0 then 2*m else 0) + u (i-1) + u (i+1)
def quiet (m : Nat) (u : Log) := ∀ i, ¬hot m u i

abbrev Move := Int → Nat → Nat → Prop
inductive Play (m : Nat) (R : Move) : Log → Nat → Nat → Prop
  | stop {u a} : quiet m u → Play m R u a a
  | spill {u i a b c} : hot m u i → R i a b →
      Play m R (add u i) b c → Play m R u a c

def runs : Nat → Nat → Nat → Prop
  | 0,m,b => b = m+1
  | d+1,m,b => Play m (fun i => runs (d - i.natAbs)) zero m b
termination_by d _ _ => d
decreasing_by omega

def floor (m : Nat) := minimum (runs m m)

end Sand

def fortySixthEntry := Sand.floor fortyFifthEntry

namespace Sand

def triangle : Nat → Nat
  | 0 => 0
  | k+1 => triangle k + (k+1)
def cap (m : Nat) (i : Int) := triangle (m-i.natAbs)
def under (m : Nat) (u : Log) := ∀ i, u i ≤ cap m i

theorem balance (m k : Nat) :
    triangle (m-(k+1)) + triangle (m- (k-1)) ≤ 2*triangle (m-k)+1 ∨ k = 0 := by
  by_cases e : k = 0
  · exact .inr e
  left
  by_cases h : k ≤ m
  · rw [show m-(k-1) = m-k+1 by omega,triangle]
    by_cases t : k = m
    · subst k; simp [triangle]
    have g : triangle (m-k) = triangle (m-(k+1)) + (m-k) := by
      conv => lhs; rw [show m-k=m-(k+1)+1 by omega,triangle]
      omega
    omega
  simp [Nat.sub_eq_zero_of_le (show m ≤ k-1 by omega),Nat.sub_eq_zero_of_le
    (show m ≤ k+1 by omega),triangle]

theorem stable (m) : quiet m (cap m) := by
  intro i
  unfold hot cap
  have s := balance m i.natAbs
  split
  next e =>
    subst i
    simp only [Int.natAbs_zero,Nat.sub_zero,Int.zero_sub,Int.natAbs_neg,
      Int.zero_add,Int.natAbs_one]
    cases m with
    | zero => decide
    | succ m => rw [triangle,Nat.add_sub_cancel];omega
  next e =>
    rcases (show i < 0 ∨ 0 < i by omega) with h|h
    · rw [show (i-1).natAbs=i.natAbs+1 by omega,
        show (i+1).natAbs=i.natAbs-1 by omega]
      omega
    rw [show (i+1).natAbs=i.natAbs+1 by omega,
      show (i-1).natAbs=i.natAbs-1 by omega]
    omega

variable {u : Log} {m : Nat} {i : Int}

theorem room (v : under m u) (h : hot m u i) : u i < cap m i := by
  have a := v (i-1)
  have b := v (i+1)
  have t := stable m i
  unfold hot at h t
  omega

theorem preserve (v : under m u) (h : hot m u i) : under m (add u i) := by
  intro j
  by_cases e : j = i
  · subst j
    simpa only [add,ite_true] using (show u i + 1 ≤ cap m i from room v h)
  simpa only [add,ite_eq_right e] using v j

def sites (m : Nat) := (List.range (2*m+1)).map (fun x : Nat => (x : Int) - (m : Int))
def budget (m : Nat) (u : Log) : List Int → Nat
  | [] => 0
  | i::l => cap m i - u i + budget m u l

theorem spend (v : under m u) (h : hot m u i) (l) :
    budget m (add u i) l ≤ budget m u l ∧ (i ∈ l → budget m (add u i) l < budget m u l) := by
  induction l with
  | nil => simp [budget]
  | cons j l ih =>
    rw [budget,budget,List.mem_cons]
    by_cases e : j = i
    · subst j
      have g := room v h
      have t : add u i i = u i + 1 := by simp [add]
      omega
    rw [show add u i j = u j by simp [add,e]]
    exact ⟨Nat.add_le_add_left ih.1 _,fun w =>
      Nat.add_lt_add_left (ih.2 (w.resolve_left (Ne.symm e))) _⟩

theorem tick (v : under m u) (h : hot m u i) :
    budget m (add u i) (sites m) < budget m u (sites m) := by
  apply (spend v h _).2
  have t : i.natAbs < m := by
    have g := room v h
    apply Classical.byContradiction
    intro w
    simp [cap,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt w),triangle] at g
  exact List.mem_map.mpr ⟨(i+m).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem legal {R : Move} (e : ∀ i a, ∃ b, R i a b) (v : under m u) (a) :
    ∃ b, Play m R u a b := by
  generalize ht : budget m u (sites m) = t
  induction t using Nat.strongRecOn generalizing u a with
  | ind t ih =>
    by_cases h : quiet m u
    · exact ⟨a,.stop h⟩
    obtain ⟨i,f⟩ := Classical.not_forall.mp h
    have g := Classical.not_not.mp f
    obtain ⟨b,r⟩ := e i a
    obtain ⟨c,q⟩ := ih _ (ht ▸ tick v g) (preserve v g) b rfl
    exact ⟨c,.spill g r q⟩

theorem done (d m) : ∃ b, runs d m b := by
  induction d using Nat.strongRecOn generalizing m with
  | ind d ih =>
    cases d with
    | zero => exact ⟨m+1,by rw [runs]⟩
    | succ d =>
      simp only [runs]
      exact legal (fun i a => ih _ (by omega : d - i.natAbs < d+1) a)
        (fun _ => Nat.zero_le _) _

theorem achieved (m) : runs m m (floor m) := (minimumSpec (done m m)).1

end Sand

end
end TreeColors

/- ColorOdometer.lean -/
namespace TreeColors
noncomputable section
namespace Sand
open Vectors

theorem slope {m u} (h : quiet m u) (i e : Int) (w : e = 1 ∨ e = -1) (k : Nat)
    (g : u (i+e) + k ≤ u i) : triangle k ≤ u i := by
  induction k generalizing i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have p := h (i+e)
    unfold hot at p
    have q : u (i+e+e) + k ≤ u (i+e) := by
      rcases w with rfl|rfl
      · rw [show i+1-1=i by omega] at p
        omega
      rw [show i + -1 + 1 = i by omega] at p
      rw [show i + -1 + -1=i + -1 - 1 by omega]
      omega
    rw [triangle]
    exact Nat.le_trans (Nat.add_le_add_right (ih _ q) _) g

theorem center {m u} (h : quiet m u) : triangle m ≤ u 0 := by
  have p := h 0
  simp only [hot,ite_true] at p
  by_cases g : u (0+1) + m ≤ u 0
  · exact slope h 0 1 (.inl rfl) m g
  exact slope h 0 (-1) (.inr rfl) m (by rw [show (0:Int)+ -1=0-1 by omega];omega)

theorem exactCenter {m u} (h : quiet m u) (v : under m u) : u 0 = triangle m :=
  Nat.le_antisymm (by simpa [cap] using v 0) (center h)

theorem stack {x y} (d k : Nat) (h : x ≤ y) :
    repeatOp (finish d) k x ≤ repeatOp (finish d) k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Ramsey.weak (Series.climbs d) ih

theorem count {m a b u d R} (p : Play m R u a b)
    (h : ∀ i x y, R i x y → 2 ≤ x → finish (d - i.natAbs) x ≤ y) (f : 2 ≤ a) :
    repeatOp (finish d) (triangle m - u 0) a ≤ b := by
  induction p with
  | @stop u a t =>
    rw [Nat.sub_eq_zero_of_le (center t)]
    exact Nat.le_refl _
  | @spill u i a y z _ e _ ih =>
    have s := h i a y e f
    have r : a ≤ y := Nat.le_trans (Nat.le_of_lt (further _ _)) s
    apply Nat.le_trans _ (ih (Nat.le_trans f r))
    by_cases l : i = 0
    · subst i
      simp only [Int.natAbs_zero,Nat.sub_zero] at s
      by_cases g : triangle m ≤ u 0
      · simp only [add,ite_true,Nat.sub_eq_zero_of_le g,
          Nat.sub_eq_zero_of_le (by omega : triangle m ≤ u 0 + 1),repeatOp]
        exact Nat.le_trans (Nat.le_of_lt (further _ _)) s
      simp only [add,ite_true]
      rw [show triangle m-u 0=triangle m-(u 0+1)+1 by omega,turn]
      exact stack d _ s
    rw [show add u i 0 = u 0 by simp [add,Ne.symm l]]
    exact stack d _ (Nat.le_trans (Nat.le_of_lt (further _ _)) s)

theorem enough {m} (e : 2 ≤ m) : m+1 ≤ triangle m := by
  match m with
  | 0 | 1 => omega
  | k+2 =>
    rw [triangle,triangle]
    omega

theorem finalLog {m R a b u} (v : under m u) (p : Play m R u a b) :
    ∃ w, under m w ∧ quiet m w ∧ w 0 = triangle m ∧ ∀ j, u j ≤ w j := by
  induction p with
  | stop h => exact ⟨_,v,h,exactCenter h v,fun _ => Nat.le_refl _⟩
  | @spill u i a b c e _ _ ih =>
    obtain ⟨w,r,t,g,h⟩ := ih (preserve v e)
    refine ⟨w,r,t,g,fun j => Nat.le_trans ?_ (h j)⟩
    unfold add
    split <;> omega

theorem least {m x} (p : runs m m x) : floor m ≤ x :=
  (minimumSpec (done m m)).2 _ p

theorem guarantee {d x y} (p : runs d x y) (h : 2 ≤ x) : finish d x ≤ y := by
  induction d using Nat.strongRecOn generalizing x y with
  | ind d ih =>
    cases d with
    | zero =>
      rw [runs] at p
      exact Nat.le_of_eq p.symm
    | succ d =>
      rw [runs] at p
      have v := count (d:=d) p (fun i _ _ e f => ih (d-i.natAbs) (by omega) e f) h
      rw [show zero 0 = 0 from rfl,Nat.sub_zero] at v
      rw [finish]
      have g : Increases (fun k => repeatOp (finish d) k x) :=
        increasesOfStep (fun _ => further _ _)
      exact Nat.le_trans (Ramsey.weak g (enough h)) v

theorem lower {m} (h : 4 ≤ m) : PlotScale.unit m < floor m :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (Reactor.payoff h))
    (guarantee (achieved m) (by omega))

end Sand

theorem fortyFifthLarge : 256 ≤ fortyFifthEntry :=
  Nat.le_trans fortyFourthLarge (Nat.le_of_lt fortyFifthWins)

namespace PlotScale
theorem fortySixthJump : unit fortyFifthEntry < fortySixthEntry :=
  Sand.lower (Nat.le_trans (by decide) fortyFifthLarge)
end PlotScale

theorem fortySixthWins : fortyFifthEntry < fortySixthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyFifthLarge)) PlotScale.fortySixthJump

end
end TreeColors

/- ColorDial.lean -/
namespace TreeColors
noncomputable section
namespace Dial
open Suite Query

def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | t+1 => ((pair t).2, (pair t).1 + (pair t).2)

def invisible (n d : Nat) :=
  ∀ f, Allowed n f → ∀ x : Nat, f (x+d).testBit = f x.testBit
def reset (n t : Nat) :=
  0 < t ∧ invisible n (pair t).1 ∧ invisible n ((pair t).2 - 1)
def wait (n : Nat) := minimum (reset n)

end Dial

def fortySeventhEntry := Dial.wait fortySixthEntry

namespace Dial
open Suite Query

theorem packed (k) (a : Tape) : ∃ x : Nat, Agree k a x.testBit := by
  induction k generalizing a with
  | zero => exact ⟨0,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ k ih =>
    obtain ⟨x,h⟩ := ih (fun i => a (i+1))
    refine ⟨2*x+(a 0).toNat,?_⟩
    rintro (_|i) p
    · rw [Nat.testBit_zero]
      cases a 0 <;> simp <;> omega
    rw [Nat.testBit_succ,show (2*x+(a 0).toNat)/2=x by cases a 0 <;> simp <;> omega]
    exact h i (by omega)

theorem equalMod {k x y : Nat} : Agree k x.testBit y.testBit ↔ x%2^k = y%2^k := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases e : i < k
    · rw [h _ e]
    simp [e]
  intro h i e
  have v := congrArg (fun a : Nat => a.testBit i) h
  simpa [Nat.testBit_mod_two_pow,e] using v

theorem quiet {n d} (h : 2^horizon n ∣ d) : invisible n d := by
  obtain ⟨u,rfl⟩ := h
  intro f e x
  exact universal n _ e _ _ (equalMod.mpr (Nat.add_mul_mod_self_left ..))

theorem times {n d} (h : invisible n d) (k) : invisible n (d*k) := by
  induction k with
  | zero => simp [invisible]
  | succ k ih =>
    intro f p x
    rw [Nat.mul_succ,← Nat.add_assoc,h f p,ih f p]

theorem half {k d : Nat} (v : ¬2^(k+1) ∣ d) :
    ∃ a b, d*a = 2^k + 2^(k+1)*b := by
  induction k with
  | zero =>
    exact ⟨1,d/2,by simp only [Nat.pow_zero,Nat.mul_one] at *;omega⟩
  | succ k ih =>
    by_cases h : 2^(k+1) ∣ d
    · obtain ⟨a,rfl⟩ := h
      have e : ¬2 ∣ a := by
        intro t
        apply v
        rw [Nat.pow_succ]
        exact Nat.mul_dvd_mul_left _ t
      refine ⟨1,a/2,?_⟩
      rw [Nat.mul_one, Nat.pow_succ _ (k+1)]
      conv => lhs; rhs; rw [show a = 1+2*(a/2) by omega]
      grind
    obtain ⟨a,b,s⟩ := ih h
    exact ⟨a*2,b,by rw [← Nat.mul_assoc,s,Nat.pow_succ _ (k+1),Nat.pow_succ _ k];grind⟩

theorem smaller {n k} (u : EnoughBits n (k+1)) (p : invisible n (2^k)) : EnoughBits n k := by
  intro f h x y t
  obtain ⟨a,w⟩ := packed (k+1) x
  obtain ⟨b,v⟩ := packed (k+1) y
  rw [u _ h _ _ w,u _ h _ _ v]
  have r : a%2^k = b%2^k := equalMod.mp (fun i l =>
    (w i (by omega)).symm.trans ((t i l).trans (v i (by omega))))
  have fromRes (z : Nat) : f z.testBit = f (z%2^k).testBit := by
    have e := times p (z/2^k) _ h (z%2^k)
    rwa [Nat.mod_add_div] at e
  exact (fromRes a).trans (r ▸ (fromRes b).symm)

theorem silence (n d) : invisible n d ↔ 2^horizon n ∣ d := by
  refine ⟨fun h => ?_,quiet⟩
  cases e : horizon n with
  | zero => simp
  | succ k =>
    apply Classical.byContradiction
    intro v
    obtain ⟨a,b,g⟩ := half v
    have w := times h a
    rw [g] at w
    have z : invisible n (2^(k+1)*b) := quiet (by rw [e];exact Nat.dvd_mul_right _ _)
    have p : invisible n (2^k) := by
      intro f t x
      have s := w _ t x
      rwa [← Nat.add_assoc,z _ t] at s
    have q := smaller (n:=n) (e ▸ universal n) p
    have l : horizon n ≤ k := (minimumSpec (P:=EnoughBits n) ⟨_,q⟩).2 _ q
    omega

end Dial

end
end TreeColors

/- ColorPisano.lean -/
namespace TreeColors
noncomputable section
namespace Dial

def returns (m t : Nat) := ∃ a b, pair t = (m*a,1+m*b)
def period (k : Nat) := 3*2^k

theorem order (t) : (pair t).1 ≤ (pair t).2 ∧ 0 < (pair t).2 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pair]; simp only;omega

theorem addition (t s : Nat) :
    (pair (t+s)).1 + (pair t).1 * (pair s).1 =
      (pair t).2 * (pair s).1 + (pair t).1 * (pair s).2 ∧
    (pair (t+s)).2 = (pair t).1 * (pair s).1 + (pair t).2 * (pair s).2 := by
  induction s with
  | zero => simp [pair]
  | succ s ih =>
    rw [Nat.add_succ,pair,pair]
    simp only
    grind

theorem shift {m t} (h : returns m t) (s) :
    ∃ a b, pair (t+s) = ((pair s).1+m*a,(pair s).2+m*b) := by
  induction s with
  | zero => simpa [pair,returns] using h
  | succ s ih =>
    obtain ⟨a,b,e⟩ := ih
    refine ⟨b,a+b,?_⟩
    rw [Nat.add_succ,pair,pair,e]
    simp only
    grind

theorem doubled {k t a b} (h : pair t = (2^(k+1)*a,1+2^(k+1)*b)) :
    ∃ c, pair (t+t) = (2^(k+2)*c,1+2^(k+2)*(b+2^k*(a*a+b*b))) := by
  obtain ⟨s,w⟩ := addition t t
  rw [h] at s w
  simp only at s w
  have l := (order t).1
  rw [h] at l
  simp only at l
  have g : a ≤ b := by
    apply Nat.le_of_not_gt
    intro e
    have y := Nat.mul_le_mul_left (2^(k+1)) e
    rw [Nat.mul_succ] at y
    have j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega)
    omega
  obtain ⟨v,r⟩ := Nat.exists_eq_add_of_le g
  subst b
  refine ⟨a+2^k*a*(a+2*v),?_⟩
  rw [Nat.pow_succ _ (k+1),Nat.pow_succ _ k]
  rw [Nat.pow_succ _ k] at s w
  apply Prod.ext <;> simp only <;> grind

theorem lift (k) : ∃ a b, pair (period k) = (2^(k+1)*a,1+2^(k+1)*b) ∧ b%2=1 := by
  induction k with
  | zero => exact ⟨1,1,rfl,rfl⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨2,3,rfl,rfl⟩
    | succ k =>
      obtain ⟨a,b,e,h⟩ := ih
      obtain ⟨c,q⟩ := doubled e
      rw [show period (k+1+1)=period (k+1)+period (k+1) by
        unfold period; rw [Nat.pow_succ _ (k+1),← Nat.mul_assoc];omega]
      refine ⟨c,_,q,?_⟩
      rw [Nat.pow_succ _ k,show 2^k*2*(a*a+b*b)=2*(2^k*(a*a+b*b)) by ac_rfl]
      omega

theorem arrives (k) : returns (2^(k+1)) (period k) := by
  obtain ⟨a,b,e,_⟩ := lift k
  exact ⟨a,b,e⟩

theorem sharp (k) : ¬returns (2^(k+2)) (period k) := by
  obtain ⟨a,b,e,w⟩ := lift k
  rintro ⟨c,d,q⟩
  rw [e,Nat.pow_succ _ (k+1),Nat.mul_assoc _ 2 d] at q
  have t : b = 2*d := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
    (Nat.add_left_cancel (congrArg Prod.snd q))
  omega

theorem divides {m t} :
    returns m t ↔ m ∣ (pair t).1 ∧ m ∣ (pair t).2-1 := by
  constructor
  · rintro ⟨a,b,e⟩
    rw [e]
    exact ⟨⟨a,rfl⟩,⟨b,by simp⟩⟩
  rintro ⟨⟨a,e⟩,⟨b,g⟩⟩
  have q := (order t).2
  exact ⟨a,b,Prod.ext e (by simp only;omega)⟩

theorem cancel {m t s} (h : returns m t) (v : returns m (t+s)) : returns m s := by
  obtain ⟨a,b,e⟩ := shift h s
  rw [divides,e] at v
  simp only at v
  have g := (order s).2
  rw [show (pair s).2 + m*b - 1=(pair s).2-1+m*b by omega] at v
  exact divides.mpr ⟨(Nat.dvd_add_iff_left (Nat.dvd_mul_right m a)).mpr v.1,
    (Nat.dvd_add_iff_left (Nat.dvd_mul_right m b)).mpr v.2⟩

theorem first (k t) (p : 0 < t) (h : returns (2^(k+1)) t) : period k ≤ t := by
  induction k generalizing t with
  | zero =>
    apply Nat.le_of_not_gt
    intro g
    have u : t=1 ∨ t=2 := by change t < 3 at g;omega
    rw [divides] at h
    rcases u with rfl|rfl <;> revert h <;> decide
  | succ k ih =>
    have d := Nat.pow_dvd_pow 2 (Nat.le_succ (k+1))
    have r := divides.mp h
    have v := divides.mpr ⟨Nat.dvd_trans d r.1,Nat.dvd_trans d r.2⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (ih _ p v)
    have y : 0 < s := Nat.pos_of_ne_zero fun w => sharp k (by simpa [w] using h)
    have u := ih s y (cancel (arrives k) v)
    rw [show period (k+1)=period k+period k by
      unfold period; rw [Nat.pow_succ,← Nat.mul_assoc];omega]
    omega

end Dial

end
end TreeColors

/- ColorReturn.lean -/
namespace TreeColors
noncomputable section
namespace Dial
open PlotScale Scan Query Suite

theorem formula {n k} (h : horizon n = k+1) : reset n (wait n) ∧ wait n = period k := by
  have same (t) : reset n t ↔ 0 < t ∧ returns (2^(k+1)) t := by
    rw [reset,silence,silence,h,divides]
  have v : reset n (period k) := (same _).mpr
    ⟨Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),arrives _⟩
  obtain ⟨e,g⟩ := minimumSpec (P:=reset n) ⟨_,v⟩
  have u := (same _).mp e
  exact ⟨e,Nat.le_antisymm (g _ v) (first _ _ u.1 u.2)⟩

theorem span {n} (h : 64 ≤ n) :
    repeatOp unit (Machine.best n) (Machine.best n) + 2 ≤ horizon n := by
  obtain ⟨p,e,l,b⟩ := (Machine.bestSpec (by omega : 2 ≤ n)).1
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have f : Allowed n (fun x => seen x 0 (repeatOp unit (Machine.best n) (Machine.best n)+2)) :=
    ⟨device p e,⟨l,Nat.le_trans overhead h⟩,window (by omega) b⟩
  exact (optimalOR _).2 _ ⟨_,tableOK (universal n _ f),tableHeight _ _⟩

theorem great {n} (h : 64 ≤ n) : 2^(2^repeatOp unit (Machine.best n) n) < wait n := by
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have q := span h
  have v := Intervals.exponential (by omega : 4 ≤ n) g (Machine.best n-1)
  rw [show Machine.best n-1+1 = Machine.best n by omega] at v
  cases e : horizon n with
  | zero => omega
  | succ k =>
    rw [(formula e).2,period]
    have u := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2^repeatOp unit (Machine.best n) n ≤ k by omega)
    have p : 0 < 2^k := Nat.pow_pos (by decide)
    omega

theorem lower {n} (h : 64 ≤ n) : repeatOp unit (Machine.best n) n < wait n :=
  Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans Nat.lt_two_pow_self (great h))

end Dial

theorem fortySixthLarge : 256 ≤ fortySixthEntry :=
  Nat.le_trans fortyFifthLarge (Nat.le_of_lt fortySixthWins)

namespace PlotScale
theorem fortySeventhJump :
    repeatOp unit (Machine.best fortySixthEntry) fortySixthEntry < fortySeventhEntry :=
  Dial.lower (Nat.le_trans (by decide) fortySixthLarge)
end PlotScale

theorem fortySeventhWins : fortySixthEntry < fortySeventhEntry := by
  have h := fortySixthLarge
  have b : fortySixthEntry < Machine.best fortySixthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fortySixthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fortySixthEntry))
    PlotScale.fortySeventhJump

end
end TreeColors

/- ColorBoard.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Partite
open Ramsey

abbrev Links (X : Type) := Nat → Nat → X → X → Prop
abbrev Paint (X : Type) := Nat → Nat → X → X → Nat
abbrev Shape := Nat → Nat → Prop
def Valid {X} (n : Nat) (C : Paint X) := ∀ i j x y, C i j x y < n

def Shows {X} (n k : Nat) (L : List X) (G : Links X) :=
  ∀ C, Valid n C → ∃ f, Increases f ∧ f (demand n 2 f - 1) < k ∧
    ∃ c, ∀ H : Shape, ∃ v : Nat → X, (∀ i, v i ∈ L) ∧
      ∀ a b, a < b → b < demand n 2 f →
        (G (f a) (f b) (v a) (v b) ↔ H a b) ∧
        (H a b → C (f a) (f b) (v a) (v b) = c)

def supports (n t : Nat) :=
  ∃ (k : Nat) (X : Type) (L : List X) (G : Links X),
    L ≠ [] ∧ k * L.length = t ∧ Shows n k L G
def size (n) := minimum (supports n)

end Partite

def fortyEighthEntry := Partite.size fortySeventhEntry

namespace Partite
open Alphabet
variable {X Y : Type}

def Copy (L : List X) (G : Links X) (M : List Y) (F : Links Y) (p : Nat → X → Y) :=
  (∀ i x, x ∈ L → p i x ∈ M) ∧
  ∀ i j, i < j → ∀ x ∈ L, ∀ y ∈ L, F i j (p i x) (p j y) ↔ G i j x y

def pulled (C : Paint Y) (p : Nat → X → Y) : Paint X := fun i j x y => C i j (p i x) (p j y)

def FlatAt (L : List X) (G : Links X) (C : Paint X) (i j c : Nat) :=
  ∀ x ∈ L, ∀ y ∈ L, G i j x y → C i j x y = c

def Lift (n : Nat) (qs : List (Nat × Nat)) (L : List X) (G : Links X) :=
  ∃ (Y : Type) (M : List Y) (F : Links Y), M ≠ [] ∧ ∀ C, Valid n C →
    ∃ p, Copy L G M F p ∧ ∃ D : Nat → Nat → Nat, (∀ i j, D i j < n) ∧
      ∀ i j, (i,j) ∈ qs → FlatAt L G (pulled C p) i j (D i j)

/-- A vertex in either chosen part becomes a word.
Other vertices remember a coordinate where a blank was filled. -/
abbrev Node (X : Type) := List X × Nat

def names (L : List X) (N : Nat) : List (Node X) :=
  (words L (N+1)).flatMap fun w => (List.range (N+1)).map (fun i => (w,i))

def both (R : X → X → Prop) : List X → List X → Prop
  | [],[] => True
  | x::u,y::v => R x y ∧ both R u v
  | _,_ => False

def read (x : Node X) (h : Nat) (z : X) := x.1.getD h (x.1.getD 0 z)

def graph (G : Links X) (r s : Nat) (z : X) : Links (Node X) := fun i j x y =>
  if i = r ∧ j = s then both (G i j) x.1 y.1 else
    G i j (read x y.2 z) (read y x.2 z)

def plant (l : Line) (w : Nat → X) (a : X) :=
  l.map (fun e => (e.map w).getD a)

def embed (r s : Nat) (l : Line) (W : Nat → X × X) (h : Nat) (i : Nat) (a : X) : Node X :=
  if i = r then (plant l (fun k => (W k).1) a,0)
  else if i = s then (plant l (fun k => (W k).2) a,0)
  else ([a],h)

theorem origin {l : Line} {h} (e : l[h]? = some none) (a : X) (w : Nat → X) (z) :
    read (plant l w a,0) h z = a := by
  simp [plant,read,List.getD_eq_getElem?_getD,e]

theorem other (a : X) (i j z) : read ([a],i) j z = a := by
  cases j <;> simp [read]

theorem relation (R : X → X → Prop) (W : Nat → X × X) (x y : X) (l : Line)
    (e : ∀ k, R (W k).1 (W k).2) :
    both R (plant l (fun k => (W k).1) x) (plant l (fun k => (W k).2) y) ↔
    (none ∈ l → R x y) := by
  induction l with
  | nil => simp [plant,both]
  | cons a l ih =>
    unfold plant at *
    cases a with
    | none => simp only [List.map_cons,both,ih,Option.map_none,Option.getD_none];simp;grind
    | some a => simp [both,ih,e]

theorem link {r s i j h : Nat} {l : Line} {G : Links X} {W : Nat → X × X}
    (t : r < s) (f : i < j) (p : l[h]? = some none)
    (e : ∀ k, G r s (W k).1 (W k).2) (z x y : X) :
    graph G r s z i j (embed r s l W h i x) (embed r s l W h j y) ↔ G i j x y := by
  unfold graph
  split
  next a =>
    obtain ⟨rfl,rfl⟩ := a
    have v : none ∈ l := List.mem_iff_getElem?.mpr ⟨_,p⟩
    simp only [embed,ite_true,ite_eq_right (Nat.ne_of_gt t),relation _ _ _ _ _ e,v,true_implies]
  next a =>
    unfold embed
    split <;> split <;> try split <;> try split
    all_goals first | solve | omega | simp only [origin p,other]

theorem grow {l : Line} {L : List X} {w : Nat → X} {a : X}
    (e : ∀ k, w k ∈ L) (f : a ∈ L) :
    plant l w a ∈ words L (l.length+1) := by
  apply wordsMem (by simp [plant])
  intro b t
  obtain ⟨_|k,_,rfl⟩ := List.mem_map.mp t
  · exact f
  exact e k

theorem listed {r s i h} {l : Line} {L : List X} {W : Nat → X × X} {a}
    (p : l[h]? = some none) (e : ∀ k, (W k).1 ∈ L ∧ (W k).2 ∈ L) (f : a ∈ L) :
    embed r s l W h i a ∈ names L l.length := by
  obtain ⟨q,_⟩ := List.getElem?_eq_some_iff.mp p
  unfold embed names
  split
  · exact List.mem_flatMap.mpr ⟨_,grow (fun k => (e k).1) f,
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.succ_pos _),rfl⟩⟩
  split
  · exact List.mem_flatMap.mpr ⟨_,grow (fun k => (e k).2) f,
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.succ_pos _),rfl⟩⟩
  have b : [a] ∈ words L (l.length+1) := wordsMem (by simp) (by simpa)
  exact List.mem_flatMap.mpr ⟨_,b,List.mem_map.mpr ⟨h,List.mem_range.mpr (by omega),rfl⟩⟩

end Partite

end
end TreeColors

/- ColorPartite.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Partite
open Alphabet
variable {X : Type} {n r s : Nat} {L : List X} {G : Links X}

def pairs (L : List X) := L.flatMap fun a => L.map (fun b => (a,b))
def edges (L : List X) (G : Links X) (r s : Nat) :=
  (pairs L).filter (fun p => decide (G r s p.1 p.2))

theorem edge {x y : X} :
    (x,y) ∈ edges L G r s ↔ x ∈ L ∧ y ∈ L ∧ G r s x y := by
  simp [edges,pairs]
  grind

theorem trivialLift (a : 0 < n) (v : L ≠ []) (G : Links X) : Lift n [] L G := by
  refine ⟨X,L,G,v,fun _ _ => ⟨fun _ x => x,⟨fun _ _ h => h,fun _ _ _ _ _ _ _ => Iff.rfl⟩,
    fun _ _ => 0,fun _ _ => a,?_⟩⟩
  simp

def toNode (W : Nat → X) (w : Word) : Node X := (w.map W,0)

theorem insert (l : Line) (i) (w : Nat → X) :
    toNode w (fill l i) = (plant l w (w i),0) := by
  unfold fill toNode plant
  rw [List.map_map]
  congr 2
  funext e
  cases e <;> rfl

theorem one (a : 0 < n) (v : L ≠ []) (t : r < s) : Lift n [(r,s)] L G := by
  let E := edges L G r s
  by_cases emp : E = []
  · refine ⟨X,L,G,v,fun C _ => ⟨fun _ x => x,⟨fun _ _ h => h,fun _ _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ => 0,fun _ _ => a,?_⟩⟩
    intro i j g x u y w b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
    have z : (x,y) ∈ E := edge.mpr ⟨u,w,b⟩
    rw [emp] at z
    contradiction
  obtain ⟨⟨x,y⟩,m⟩ := List.exists_mem_of_ne_nil E emp
  let W := fun k => E.getD k (x,y)
  have all (k) : (W k).1 ∈ L ∧ (W k).2 ∈ L ∧ G r s (W k).1 (W k).2 := by
    apply edge.mp
    change W k ∈ E
    unfold W
    rw [List.getD_eq_getElem?_getD]
    cases e : E[k]? with
    | none => exact m
    | some b => exact List.mem_iff_getElem?.mpr ⟨_,e⟩
  obtain ⟨N,U⟩ := hj E.length Nat (List.range n)
  refine ⟨Node X,names L N,graph G r s x,?_,?_⟩
  · have e : ([],0) ∈ names L N := List.mem_flatMap.mpr ⟨[],wordsMem (by simp) (by simp),
      List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩⟩
    exact List.ne_nil_of_mem e
  intro C b
  let left := fun k => (W k).1
  let right := fun k => (W k).2
  let D := fun w => C r s (toNode left w) (toNode right w)
  obtain ⟨l,valid,len,q⟩ := U D (fun w => List.mem_range.mpr (b ..))
  obtain ⟨h,p⟩ := List.mem_iff_getElem?.mp valid.1
  subst N
  refine ⟨embed r s l W h, ⟨fun _ _ e =>
    listed p (fun k => ⟨(all k).1,(all k).2.1⟩) e,
    fun _ _ u x _ y _ => link t u p (fun k => (all k).2.2) _ x y⟩,
    fun _ _ => D (fill l 0),fun _ _ => b ..,?_⟩
  intro i j e u f w z d
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
  obtain ⟨k,jk⟩ := List.mem_iff_getElem?.mp (show (u,w) ∈ E from edge.mpr ⟨f,z,d⟩)
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp jk
  have lft : left k = u := by simp [left,W,List.getD_eq_getElem?_getD,jk]
  have rgt : right k = w := by simp [right,W,List.getD_eq_getElem?_getD,jk]
  have mono := q k (by omega)
  unfold D at mono
  rw [insert,insert,lft,rgt] at mono
  simpa only [pulled,embed,ite_true,ite_eq_right (Nat.ne_of_gt t)] using mono

theorem allPairs (a : 0 < n) (qs : List (Nat × Nat)) (sorted : ∀ p ∈ qs, p.1 < p.2)
    (v : L ≠ []) (G : Links X) : Lift n qs L G := by
  induction qs with
  | nil => exact trivialLift a v G
  | cons p qs ih =>
    obtain ⟨r,s⟩ := p
    obtain ⟨lt,b⟩ := List.forall_mem_cons.mp sorted
    obtain ⟨Y,M,F,w,g⟩ := ih b
    obtain ⟨Z,T,H,u,jc⟩ := one (G:=F) (r:=r) (s:=s) a w lt
    refine ⟨Z,T,H,u,?_⟩
    intro C d
    obtain ⟨p,cp,A,am,o⟩ := jc C d
    obtain ⟨q,cq,B,bm,y⟩ := g (pulled C p) (fun _ _ _ _ => d ..)
    refine ⟨fun i x => p i (q i x), ⟨fun i x e => cp.1 i _ (cq.1 i x e),?_⟩,
      fun i j => if i=r ∧ j=s then A i j else B i j,?_,?_⟩
    · intro i j e x t y w
      exact (cp.2 i j e _ (cq.1 i _ t) _ (cq.1 j _ w)).trans (cq.2 i j e x t y w)
    · intro i j; dsimp only; split
      · exact am _ _
      exact bm _ _
    intro i j m
    dsimp only
    split
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      intro x t z f e
      exact o i j List.mem_cons_self _ (cq.1 i _ t) _ (cq.1 j _ f) ((cq.2 i j lt x t z f).mpr e)
    next ne =>
      have h := (List.mem_cons.mp m).resolve_left (fun e => ne (Prod.mk.inj e))
      exact y i j h

end Partite

end
end TreeColors

/- ColorDisplay.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Partite
open Query Suite
variable {n k : Nat}

def pairsBelow (k : Nat) := (pairs (List.range k)).filter (fun p => decide (p.1 < p.2))
def seed : Links Tape := fun _ j x _ => x j = true

theorem initial (k : Nat) (H : Shape) {f} (a : Increases f) :
    ∃ w : Nat → Tape, (∀ i, w i ∈ inputs k) ∧
      ∀ i j, f j < k → (seed (f i) (f j) (w i) (w j) ↔ H i j) := by
  let t := fun i u => decide (∃ b, f b = u ∧ H i b)
  let w := fun i => choose (sampleOf k (t i))
  have d (i) : w i ∈ inputs k ∧ Agree k (t i) (w i) := choose_spec (sampleOf k (t i))
  refine ⟨w,fun i => (d i).1,?_⟩
  intro i j u
  rw [seed,← (d i).2 _ u]
  unfold t
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨b,e,h⟩
    have q : b = j := by
      rcases Nat.lt_trichotomy b j with s|s|s
      · have := a s;omega
      · exact s
      have := a s;omega
    exact q ▸ h
  exact fun h => ⟨j,rfl,h⟩

theorem sufficient (h : 0 < n) (u : Ramsey.run n 2 n < k) :
    ∃ t, supports n t := by
  have v : inputs k ≠ [] := by
    intro e
    have l := Suite.length k
    rw [e,List.length_nil] at l
    have q : 0 < 2^k := Nat.pow_pos (by decide)
    omega
  obtain ⟨Y,M,G,w,z⟩ := allPairs h (pairsBelow k)
    (fun p b => of_decide_eq_true (List.mem_filter.mp b).2) v seed
  refine ⟨_,k,Y,M,G,w,rfl,?_⟩
  intro C d
  obtain ⟨p,e,D,t,r⟩ := z C d
  let A : Ramsey.Paint := fun l => D (l.getD 0 0) (l.getD 1 0)
  have exist : Ramsey.Large n 2 k A := by
    apply Classical.byContradiction
    intro bad
    exact Nat.not_le_of_lt u ((Ramsey.exactRun (by decide : 0 < 2) h).2 k
      ⟨A,fun _ => t ..,bad⟩)
  obtain ⟨f,a,s,c,o⟩ := exist
  refine ⟨f,a,s,c,?_⟩
  intro H
  obtain ⟨m,b,l⟩ := initial k H a
  refine ⟨fun i => p (f i) (m i),fun i => e.1 _ _ (b i),?_⟩
  intro i j ij q
  have lt : f i < f j := a ij
  have fk : f j < k := Nat.lt_of_le_of_lt (Ramsey.weak a (by omega)) s
  have y := (e.2 _ _ lt _ (b i) _ (b j)).trans (l i j fk)
  refine ⟨y,?_⟩
  intro he
  have mem : (f i, f j) ∈ pairsBelow k := by
    simp [pairsBelow,pairs,lt,fk,Nat.lt_trans lt fk]
  have v := r _ _ mem _ (b i) _ (b j) ((l i j fk).mpr he)
  let g : Rate := fun u => if u = 0 then i else j+(u-1)
  have gi : Increases g := by
    intro a b z
    unfold g
    split <;> split <;> omega
  have color : D (f i) (f j) = c := by
    have ok := o g gi (show j < Ramsey.demand n 2 f from q)
    simpa [A,Ramsey.chunk,g] using ok
  exact v.trans color

theorem least (h : 0 < n) : supports n (size n) ∧ ∀ t, supports n t → size n ≤ t :=
  minimumSpec (sufficient h (Nat.lt_succ_self _))

theorem complete (h : 0 < n) : Ramsey.run n 2 n < size n := by
  obtain ⟨k,X,L,G,v,e,w⟩ := (least h).1
  obtain ⟨C,t,r⟩ := (Ramsey.exactRun (n:=n) (by decide : 0 < 2) h).1
  have b : k ≤ size n := by
    rw [← e]
    exact Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr v)
  apply Nat.lt_of_not_ge
  intro u
  obtain ⟨f,a,s,c,g⟩ := w (fun i j _ _ => C [i,j]) (fun _ _ _ _ => t _)
  obtain ⟨m,_,p⟩ := g (fun _ _ => True)
  apply r
  refine ⟨f,a,Nat.lt_of_lt_of_le s (Nat.le_trans b u),c,?_⟩
  intro l inc last
  exact (p (l 0) (l 1) (inc (by decide)) last).2 trivial

theorem lower (h : 4 ≤ n) : PlotScale.unit n < size n := by
  have r := Reactor.payoff h
  have w := Vectors.lower n n
  have d := Ramsey.fromVector (n:=n) (by omega : 0 < n) (by decide : 2 ≤ 2)
  have f := complete (by omega : 0 < n)
  omega

end Partite

theorem fortySeventhLarge : 256 ≤ fortySeventhEntry :=
  Nat.le_trans fortySixthLarge (Nat.le_of_lt fortySeventhWins)

namespace PlotScale
theorem fortyEighthJump : unit fortySeventhEntry < fortyEighthEntry :=
  Partite.lower (Nat.le_trans (by decide) fortySeventhLarge)
end PlotScale

theorem fortyEighthWins : fortySeventhEntry < fortyEighthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortySeventhLarge)) PlotScale.fortyEighthJump

end
end TreeColors

/- ColorCrossing.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Partite

variable {X : Type} {n k : Nat} {L : List X} {G : Links X}

def options (L : List X) : Nat → List (List X)
  | 0 => [[]]
  | k+1 => L.flatMap fun x => (options L k).map (x :: ·)

theorem total (L : List X) (k) : (options L k).length = L.length^k := by
  induction k with
  | zero => simp [options]
  | succ k ih =>
    rw [options,List.length_flatMap,Nat.pow_succ,Nat.mul_comm]
    simp [ih,List.map_const']

theorem pack (p : Nat → X) (g : ∀ j, p j ∈ L) (l : List Nat) :
    l.map p ∈ options L l.length := by
  induction l with
  | nil => simp [options]
  | cons i l ih =>
    rw [List.length_cons,options]
    exact List.mem_flatMap.mpr ⟨_,g i,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem crossing (a : 0 < n) (h : Shows n k L G) (d : Nat) (pos : 0 < d)
    (wide : d+d ≤ n) : 2^(d*d) ≤ L.length^(d+d) := by
  obtain ⟨f,_,_,_,w⟩ := h (fun _ _ _ _ => 0) (fun _ _ _ _ => a)
  let H := fun (z i j : Nat) => z.testBit ((j-d)+d*i) = true
  let p := fun z => choose (w (H z))
  let rows := fun z => (List.range (d+d)).map (p z)
  have recover {x y : Nat} (eq : rows x = rows y) (i j) (li : i < d) (lj : j < d) :
      H x i (d+j) ↔ H y i (d+j) := by
    have r := List.map_inj_left.mp eq
    have u (z) := ((choose_spec (w (H z))).2 i (d+j) (by omega) (by unfold Ramsey.demand;omega)).1
    have vx := u x
    dsimp only [p] at r
    rw [r i (List.mem_range.mpr (by omega)), r (d+j) (List.mem_range.mpr (by omega))] at vx
    exact vx.symm.trans (u y)
  have nodup : ((List.range (2^(d*d))).map rows).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro x y hx hy lt eq
    apply Nat.ne_of_lt lt
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : i < d*d
    · have v := recover eq (i/d) (i%d) ((Nat.div_lt_iff_lt_mul pos).mpr e) (Nat.mod_lt _ pos)
      unfold H at v
      rw [Nat.add_sub_cancel_left,Nat.mod_add_div] at v
      exact Bool.eq_iff_iff.mpr v
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt e)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (List.mem_range.mp hx) b),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (List.mem_range.mp hy) b)]
  have ub : ((List.range (2^(d*d))).map rows).length ≤ (options L (d+d)).length := by
    apply nodup.length_le_of_subset
    intro x m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    simpa [rows] using pack (p z) (choose_spec (w (H z))).1 (List.range (d+d))
  simpa [total] using ub

theorem perPart (a : 4 ≤ n) (h : Shows n k L G) : 2^(n/4) ≤ L.length := by
  let d := 2*(n/4)
  have p : 0 < d := by unfold d;omega
  have w := crossing (by omega : 0 < n) h d p (by unfold d;omega)
  have c : d*d = n/4*(d+d) := by
    rw [← Nat.two_mul d]
    unfold d
    ac_rfl
  rw [c,Nat.pow_mul] at w
  exact Nat.le_of_not_gt (fun s => Nat.not_le_of_gt (Nat.pow_lt_pow_left s (by omega)) w)

theorem product (a : 4 ≤ n) : (Ramsey.run n 2 n + 1) * 2^(n/4) ≤ size n := by
  obtain ⟨k,X,L,G,_,e,w⟩ := (least (by omega : 0 < n)).1
  obtain ⟨C,t,r⟩ := (Ramsey.exactRun (n:=n) (by decide : 0 < 2) (by omega : 0 < n)).1
  have b : Ramsey.run n 2 n < k := by
    apply Nat.lt_of_not_ge
    intro u
    obtain ⟨f,l,s,c,g⟩ := w (fun i j _ _ => C [i,j]) (fun _ _ _ _ => t _)
    obtain ⟨m,_,p⟩ := g (fun _ _ => True)
    exact r ⟨f,l,Nat.lt_of_lt_of_le s u,c,
      fun z inc last => (p (z 0) (z 1) (inc (by decide)) last).2 trivial⟩
  rw [← e]
  exact Nat.mul_le_mul b (perPart a w)

end Partite

end
end TreeColors

/- ColorCapital.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Capital

abbrev History := List Bool
abbrev Account := History → Nat

def fair (m : Nat) (w : Account) :=
  w [] = m ∧ ∀ h, w h ≤ 2*m ∧ w (false::h) + w (true::h) = 2*w h

def total (f : Account) : Nat → Account
  | 0 => f
  | k+1 => fun h => total f k (false::h) + total f k (true::h)

def noisy (w : Account) : Nat → Account
  | 0 => fun _ => 0
  | k+1 => fun h => if w (false::h) = w h ∧ w (true::h) = w h
      then noisy w k (false::h) + noisy w k (true::h) else 2^(k+1)

def good (w : Account) (t l : Nat) :=
  2 * total (noisy w l) t [] < 2^(t+l)

def enough (g : Rate) (n b : Nat) :=
  ∀ w, fair (n+1) w → ∃ t, n ≤ t ∧ t ≤ b ∧ good w t (g t - t)

def delay : Nat → Rate
  | 0 => fun n => n+1
  | d+1 => fun n => minimum (enough (delay d) n)

end Capital

def fortyNinthEntry := Capital.delay fortyEighthEntry fortyEighthEntry

namespace Capital

variable {m : Nat} {w : Account}
def energy (w : Account) : Account := fun h => w h * w h

theorem gap {a b c : Nat} (e : a+b=2*c) (q : ¬(a=c ∧ b=c)) :
    2*c*c+2 ≤ a*a+b*b := by
  have aux (x y) (h : x<c) (f : x+y=2*c) : 2*c*c+2 ≤ x*x+y*y := by
    obtain ⟨r,s⟩ := Nat.exists_eq_add_of_le h
    rw [show y=(x+1+r)+(1+r) by omega,s]
    grind
  by_cases h : a<c
  · exact aux a b h e
  rw [Nat.add_comm (a*a)]
  exact aux b a (by omega) (by omega)

theorem localBound (e : fair m w) (k) (h) :
    2^k * energy w h + noisy w k h ≤ total (energy w) k h := by
  induction k generalizing h with
  | zero => simp [total,noisy]
  | succ k ih =>
    have s := ih (false::h)
    have t := ih (true::h)
    rw [total,noisy,Nat.pow_succ]
    unfold energy at *
    dsimp only
    split
    next e =>
      rw [e.1] at s
      rw [e.2] at t
      grind
    next u =>
      have g := Nat.mul_le_mul_left (2^k) (gap (e.2 h).2 u)
      grind

theorem block (e : fair m w) (k t) (h) :
    2^k * total (energy w) t h + total (noisy w k) t h ≤ total (energy w) (t+k) h := by
  induction t generalizing h with
  | zero => rw [Nat.zero_add]; exact localBound e k h
  | succ t ih =>
    have u := ih (false::h)
    have v := ih (true::h)
    rw [Nat.succ_add,total,total,total]
    dsimp only
    grind

theorem charge (e : fair m w) {t k r} (q : ¬good w t k)
    (p : 2^t * r ≤ 2 * total (energy w) t []) :
    2^(t+k) * (r+1) ≤ 2 * total (energy w) (t+k) [] := by
  have u := Nat.mul_le_mul_left (2^k) p
  have g := block e k t []
  unfold good at q
  rw [Nat.pow_add] at q ⊢
  grind

def next (g : Rate) (t : Nat) := t+(g t - t)

theorem tick (g : Rate) (n k) : n ≤ repeatOp (next g) k n := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem mean (e : fair m w) (k h) : total w k h = 2^k*w h := by
  induction k generalizing h with
  | zero => simp [total]
  | succ k ih =>
    rw [total,Nat.pow_succ]
    dsimp only
    rw [ih,ih,← Nat.mul_add,(e.2 h).2,Nat.mul_assoc]

theorem tight (e : fair m w) (k h) : total (energy w) k h ≤ 2*m*total w k h := by
  induction k generalizing h with
  | zero => exact Nat.mul_le_mul_right _ (e.2 h).1
  | succ k ih =>
    rw [total,total]
    dsimp only
    rw [Nat.mul_add]
    exact Nat.add_le_add (ih _) (ih _)

theorem bank (g : Rate) (n k) (e : fair m w)
    (v : ∀ t, n ≤ t → t ≤ repeatOp (next g) k n → ¬good w t (g t - t)) :
    let b := repeatOp (next g) k n
    2^b * (2*m*m+k) ≤ 2 * total (energy w) b [] := by
  induction k with
  | zero =>
    have t := localBound e n []
    rw [energy,e.1] at t
    rw [repeatOp]
    dsimp only
    grind
  | succ k ih =>
    have h : repeatOp (next g) k n ≤ repeatOp (next g) (k+1) n := Nat.le_add_right ..
    exact charge e (v _ (tick _ _ _) h) (ih (fun t r p => v t r (Nat.le_trans p h)))

theorem certain (g : Rate) (n) :
    enough g n (repeatOp (next g) (2*(n+1)*(n+1)+1) n) := by
  let m := n+1
  let t := repeatOp (next g) (2*m*m+1) n
  intro w e
  apply Classical.byContradiction
  intro b
  have u := bank g n (2*m*m+1) e (fun s l h p =>
    b ⟨s,l,h,p⟩)
  have c := tight e t []
  rw [mean e,e.1] at c
  have r := Nat.le_trans u (Nat.mul_le_mul_left 2 c)
  change 2^t*(2*m*m+(2*m*m+1)) ≤ 2*(2*m*(2^t*m)) at r
  have l : 0 < 2^t := Nat.pow_pos (by decide)
  grind


end Capital

end
end TreeColors

/- ColorGambler.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Capital

def spent : List Nat → Nat → Nat
  | [],_ => 0
  | i::l,t => (if i<t then 1 else 0) + spent l t

theorem card (l t) : spent l t ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih => rw [spent,List.length_cons];split <;> omega

theorem bought (l t) :
    spent l t ≤ spent l (t+1) ∧ (t ∈ l → spent l t < spent l (t+1)) := by
  induction l with
  | nil => simp [spent]
  | cons i l ih =>
    rw [spent,spent,List.mem_cons]
    grind

def stake (l : List Nat) (m : Nat) : Account
  | [] => m
  | x::h => let u := stake l m h
            if h.length ∈ l ∧ 0 < u ∧ u < 2*m then
              (if x then u+1 else u-1)
            else u

theorem bounded (l m h) : stake l m h ≤ 2*m := by
  induction h with
  | nil => simp [stake];omega
  | cons x h ih =>
    rw [stake]
    grind

theorem play (l m) : fair m (stake l m) := by
  refine ⟨rfl,fun h => ⟨bounded _ _ _,?_⟩⟩
  rw [stake,stake]
  grind

theorem edgeCost (l m h) :
    energy (stake l m) (false::h) + energy (stake l m) (true::h) +
    2*spent l h.length ≤ 2*(energy (stake l m) h + spent l (h.length+1)) := by
  have u := bought l h.length
  unfold energy
  rw [stake,stake]
  by_cases a : h.length ∈ l ∧ 0 < stake l m h ∧ stake l m h < 2*m
  · have b := u.2 a.1
    have t : stake l m h = stake l m h - 1 + 1 := by omega
    rw [ite_eq_left a,ite_eq_left a]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    generalize stake l m h - 1 = x at t ⊢
    rw [t]
    grind
  rw [ite_eq_right a,ite_eq_right a]
  omega

theorem burn (l m k h) :
    total (energy (stake l m)) k h + 2^k*spent l h.length ≤
    2^k*(energy (stake l m) h + spent l (h.length+k)) := by
  induction k generalizing h with
  | zero => simp [total]
  | succ k ih =>
    have a := ih (false::h)
    have b := ih (true::h)
    have c := Nat.mul_le_mul_left (2^k) (edgeCost l m h)
    simp only [List.length_cons,Nat.succ_add] at a b
    rw [total,Nat.pow_succ]
    dsimp only
    grind

theorem alive (l : List Nat) (m k) (h : History) (i) (t : i ∈ l)
    (a : h.length ≤ i) (b : i < h.length+k)
    (r : 0 < stake l m h) (u : stake l m h < 2*m) :
    noisy (stake l m) k h = 2^k := by
  induction k generalizing h with
  | zero => omega
  | succ k ih =>
    rw [noisy]
    dsimp only
    split
    next g =>
      have p : h.length ≠ i := by
        intro v
        have f := g.2
        rw [stake,ite_eq_left (And.intro (v.symm ▸ t) (And.intro r u))] at f
        simp at f
      rw [ih (false::h) (by simp;omega) (by simp;omega) (by rwa [g.1]) (by rwa [g.1]),
        ih (true::h) (by simp;omega) (by simp;omega) (by rwa [g.2]) (by rwa [g.2]),
        Nat.pow_succ,Nat.mul_two]
    rfl

theorem square (m v : Nat) : 2*m*v ≤ v*v + m*m := by
  rcases Nat.le_total m v with h|h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  grind

theorem massBound (l : List Nat) (m k d) (h : History) (i) (t : i ∈ l)
    (a : h.length+d ≤ i) (b : i < h.length+d+k) :
    let w := stake l m
    2^k * (2*m * total w d h) ≤
      2^k * total (energy w) d h + m*m * total (noisy w k) d h := by
  induction d generalizing h with
  | zero =>
    simp only [total,energy]
    by_cases v : 0 < stake l m h ∧ stake l m h < 2*m
    · rw [alive l m k h i t a b v.1 v.2]
      have y := Nat.mul_le_mul_left (2^k) (square m (stake l m h))
      grind
    have e := bounded l m h
    have q : stake l m h = 0 ∨ stake l m h = 2*m := by omega
    rcases q with q|q <;> rw [q] <;> simp
  | succ d ih =>
    have v := ih (false::h) (by simp;omega) (by simp;omega)
    have u := ih (true::h) (by simp;omega) (by simp;omega)
    simp only [total] at *
    grind

theorem secured (l : List Nat) (m k t i) (r : i ∈ l) (p : t ≤ i) (q : i < t+k)
    (g : 0 < m) (h : 2*spent l t ≤ m*m) : ¬ good (stake l m) t k := by
  have e := massBound l m k t [] i r (by simpa) (by simpa)
  dsimp only at e
  rw [mean (play l m), (play l m).1] at e
  have u := burn l m t []
  simp only [energy,List.length_nil,Nat.zero_add] at u
  have y := Nat.mul_le_mul_left (2^k) u
  have z := Nat.mul_le_mul_left (2^t * 2^k) h
  have x := Nat.mul_le_mul_left (2^t * 2^k) (Nat.zero_le (spent l 0))
  intro w
  unfold good at w
  rw [Nat.pow_add] at w
  have c := Nat.mul_lt_mul_of_pos_left w (Nat.mul_pos g g)
  rw [show stake l m [] = m by rfl] at y
  grind

theorem reserve {i t l} (r : i ∈ l) (f : t ≤ i) : spent l t < l.length := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [spent,List.length_cons]
    have w := card l t
    rcases List.mem_cons.mp r with e|e
    · rw [← e,ite_eq_right (Nat.not_lt_of_ge f)]
      omega
    have v := ih e
    split <;> omega


end Capital

end
end TreeColors

/- ColorBrackets.lean -/
namespace TreeColors
noncomputable section
namespace Capital

def shift (w : Account) (j : Nat) : Account := fun h => w h+j

theorem richer {m w} (e : fair m w) (j) : fair (m+j) (shift w j) := by
  refine ⟨congrArg (·+j) e.1,fun h => ?_⟩
  have g := e.2 h
  unfold shift
  omega

theorem unchanged (w j k) : noisy (shift w j) k = noisy w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [noisy,noisy,ih]
    funext h
    simp [shift]

theorem monotone (d) {n m} (l : n ≤ m) : delay d n ≤ delay d m := by
  cases d with
  | zero => exact Nat.succ_le_succ l
  | succ d =>
    rw [delay]
    apply (minimumSpec (P:=enough (delay d) n) ⟨_,certain _ _⟩).2
    intro w e
    have v := (minimumSpec (P:=enough (delay d) m) ⟨_,certain _ _⟩).1
    have r := richer e (m-n)
    rw [show n+1+(m-n)=m+1 by omega] at r
    obtain ⟨t,h,s,p⟩ := v _ r
    rw [good,unchanged] at p
    exact ⟨t,Nat.le_trans l h,s,p⟩

def rounds (d n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => (repeatOp (delay d) (k+1) n-1)::rounds d n k

theorem lengthRounds (d n k) : (rounds d n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rounds,List.length_cons,ih]

theorem overlap (d n t k) (p : t < repeatOp (delay d) k n) (q : n ≤ t) :
    ∃ i ∈ rounds d n k, t ≤ i ∧ i < delay d t := by
  induction k with
  | zero => exact False.elim (Nat.not_le_of_lt p q)
  | succ k ih =>
    rw [rounds]
    by_cases h : t < repeatOp (delay d) k n
    · obtain ⟨i,e,b⟩ := ih h
      exact ⟨i,List.mem_cons_of_mem _ e,b⟩
    have u : repeatOp (delay d) (k+1) n ≤ delay d t :=
      monotone d (Nat.le_of_not_gt h)
    exact ⟨_,List.mem_cons_self,by omega,by omega⟩

theorem attained (d n) : enough (delay d) n (delay (d+1) n) := by
  rw [delay]
  exact (minimumSpec (P:=enough (delay d) n) ⟨_,certain _ _⟩).1

theorem starts (d n) : n ≤ delay d n := by
  cases d with
  | zero => exact Nat.le_succ n
  | succ d =>
    obtain ⟨_,u,b,_⟩ := attained d n _ (play [] (n+1))
    exact Nat.le_trans u b

theorem upper (d n) :
    delay (d+1) n ≤ repeatOp (delay d) (2*(n+1)*(n+1)+1) n := by
  have eq : next (delay d) = delay d := by
    funext i
    have h := starts d i
    unfold next
    omega
  have c := certain (delay d) n
  rw [eq] at c
  rw [delay]
  exact (minimumSpec (P:=enough (delay d) n) ⟨_,c⟩).2 _ c

theorem bracket (d n) :
    let m := n+1
    repeatOp (delay d) (m*m/2+1) n ≤ delay (d+1) n ∧
    delay (d+1) n ≤ repeatOp (delay d) (2*m*m+1) n := by
  refine ⟨?_,upper d n⟩
  let l := rounds d n ((n+1)*(n+1)/2+1)
  obtain ⟨t,u,b,e⟩ := attained d n _ (play l (n+1))
  apply Nat.le_trans _ b
  apply Nat.le_of_not_gt
  intro early
  obtain ⟨i,r,f,q⟩ := overlap d n t _ early u
  have c := reserve r f
  rw [lengthRounds] at c
  exact secured l _ _ _ i r f (by omega) (by omega) (by unfold l;omega) e

theorem forced (d n) (h : 2 ≤ n) : Vectors.finish d n ≤ delay d n := by
  induction d generalizing n with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have g (j) : repeatOp (Vectors.finish d) j n ≤ repeatOp (delay d) j n := by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j p =>
        have e := Vectors.iterGE (Vectors.further d) j n
        exact Nat.le_trans (ih _ (by omega)) (monotone _ p)
    have b : n+1 ≤ (n+1)*(n+1)/2+1 := by
      have u := Nat.mul_le_mul_right (n+1) (by omega : 2 ≤ n+1)
      omega
    rw [Vectors.finish]
    apply Nat.le_trans (g _)
    apply Nat.le_trans _ (bracket d n).1
    generalize (n+1)*(n+1)/2+1=k at *
    induction b with
    | refl => exact Nat.le_refl _
    | step _ p => exact Nat.le_trans p (starts d _)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < delay n n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (Reactor.payoff h))
    (forced n n (by omega))

end Capital

theorem fortyEighthLarge : 256 ≤ fortyEighthEntry :=
  Nat.le_trans fortySeventhLarge (Nat.le_of_lt fortyEighthWins)

namespace PlotScale
theorem fortyNinthJump : unit fortyEighthEntry < fortyNinthEntry :=
  Capital.lower (Nat.le_trans (by decide) fortyEighthLarge)
end PlotScale

theorem fortyNinthWins : fortyEighthEntry < fortyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyEighthLarge)) PlotScale.fortyNinthJump

end
end TreeColors

/- ColorPolynomial.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Powers

abbrev Pair := Nat × Nat
abbrev Dye := Nat → Nat → Nat
def points (r : Nat) (p : Pair) :=
  p.1 :: (List.range r).map (fun i => p.1 + p.2^(i+1))

def present (n N : Nat) (C : Dye) :=
  ∃ (s : Nat → Pair) (c : Nat),
    let l := n+(s 0).1+2
    (∀ i, i < l → 2 ≤ (s i).2 ∧ ∀ x ∈ points (n+i) (s i), x < N) ∧
    ∀ i j, i < j → j < l → ∀ x ∈ points (n+i) (s i), ∀ y ∈ points (n+j) (s j),
      x < y ∧ C x y = c

def all (n N : Nat) := ∀ C : Dye, (∀ x y, C x y < n) → present n N C
def size (n : Nat) := minimum (all n)

end Powers

def fiftiethEntry := Powers.size fortyNinthEntry

namespace PET

abbrev Poly := Nat → Int
abbrev Family := List Poly
def nilp : Poly := fun _ => 0
def sub (p q : Poly) : Poly := fun t => p t - q t
def shift (p : Poly) (h : Nat) : Poly := fun t => p (t+h) - p h
def diff (p : Poly) (h : Nat) := sub (shift p h) p
def deg : Nat → Poly → Prop
  | 0,p => p = nilp
  | d+1,p => ∀ h, deg d (diff p h)

variable {d : Nat} {p q : Poly}

theorem origin (e : deg d p) : p 0 = 0 := by
  induction d generalizing p with
  | zero => rw [deg] at e;rw [e];rfl
  | succ d ih =>
    rw [deg] at e
    have t := ih (e 0)
    simp [diff,shift,sub] at t
    exact t

theorem zero (d) : deg d nilp := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [deg]
    intro h
    rw [show diff nilp h = nilp by funext;simp [diff,shift,sub,nilp]]
    exact ih

theorem next (e : deg d p) : deg (d+1) p := by
  induction d generalizing p with
  | zero =>
    rw [deg] at e
    rw [e]
    exact zero _
  | succ d ih =>
    rw [deg] at e ⊢
    exact fun h => ih (e h)

theorem minus (e : deg d p) (f : deg d q) : deg d (sub p q) := by
  induction d generalizing p q with
  | zero =>
    rw [deg] at e f ⊢
    rw [e,f]
    funext; simp [sub,nilp]
  | succ d ih =>
    rw [deg] at e f ⊢
    intro h
    rw [show diff (sub p q) h = sub (diff p h) (diff q h) by
      funext; simp only [diff,sub,shift];omega]
    exact ih (e h) (f h)

theorem add (e : deg d p) (f : deg d q) : deg d (fun x => p x + q x) := by
  rw [show (fun x => p x + q x) = sub p (sub nilp q) by
    funext;simp [sub,nilp]]
  exact minus e (minus (zero _) f)

theorem shifted (e : deg (d+1) p) (h) : deg (d+1) (shift p h) := by
  have s : deg d (diff p h) := e h
  have r := add (next s) e
  simpa [diff,sub] using r

theorem constant (c : Int) (e : deg d p) : deg d (fun x => c*p x) := by
  induction d generalizing p with
  | zero => rw [deg] at e ⊢;rw [e]; funext; simp [nilp]
  | succ d ih =>
    rw [deg] at e ⊢
    intro h
    rw [show diff (fun x => c*p x) h = fun x => c*diff p h x by
      funext; simp [diff,shift,sub,Int.mul_sub]]
    exact ih (e h)

theorem line : deg 1 (fun t => (t : Int)) := by
  intro h
  change diff _ _ = nilp
  funext
  simp [diff,shift,sub,nilp]

theorem widen {r s} (e : deg r p) (h : r ≤ s) : deg s p := by
  induction h with
  | refl => exact e
  | step _ ih => exact next ih

theorem higher (e : deg d p) : deg (d+1) (fun x => (x : Int)*p x) := by
  induction d generalizing p with
  | zero =>
    rw [deg] at e
    rw [e, show (fun x : Nat => (x : Int)*nilp x) = nilp by funext; simp [nilp]]
    exact zero _
  | succ d ih =>
    intro h
    have a := ih (e h)
    have v := add (constant (p h) (widen line (by omega : 1 ≤ d+1))) (constant h (shifted e h))
    have q := add a v
    have t : diff (fun x => (x : Int)*p x) h =
        fun x : Nat => (x : Int)*diff p h x + (p h*x + h*shift p h x) := by
      funext; simp only [diff,shift,sub,Int.natCast_add];grind
    rw [t]
    exact q

def power (i t : Nat) : Int := (t : Int)^(i+1)

theorem monomial (i) : deg (i+1) (power i) := by
  induction i with
  | zero =>
    rw [show power 0 = (fun x : Nat => (x : Int)) by funext; simp [power,Int.pow_succ]]
    exact line
  | succ i ih =>
    rw [show power (i+1) = (fun x : Nat => (x : Int)*power i x) by
      funext; simp only [power,Int.pow_succ,Int.mul_comm]]
    exact higher ih

def small (d) (F : Family) := ∀ p ∈ F, deg d p
def crop (F : Family) (p : Poly) (n : Nat) : Family :=
  (F.filter (fun q => decide (q ≠ nilp))).flatMap fun q =>
    (List.range (n+1)).map (fun h => sub (shift q h) p)

theorem member {F n f} :
    f ∈ crop F p n ↔ ∃ q ∈ F, q ≠ nilp ∧ ∃ h ≤ n, sub (shift q h) p = f := by
  simp [crop,Nat.lt_succ_iff]
  grind

theorem closed {F} (e : small (d+1) F) (b : deg (d+1) p) (n) :
    small (d+1) (crop F p n) := by
  intro z u
  obtain ⟨q,v,_,h,_,rfl⟩ := member.mp u
  exact minus (shifted (e _ v) h) b

end PET

end
end TreeColors

/- ColorDescent.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace PET

structure Rule (d : Nat) (P : Family → Prop) : Prop where
  base : ∀ F, small 0 F → P F
  raise : ∀ F, small d F → ∀ p, deg d p → (∀ n, P (crop F p n)) → P F

def inside (d : Nat) (T B F : Family) :=
  ∀ q ∈ F, q ∈ B ∨ ∃ r ∈ T, deg d (sub q r)
def aux (d : Nat) (P : Family → Prop) (T B : Family) :=
  ∀ F, small (d+1) F → inside d T B F → P F

def covered (d : Nat) (T F : Family) :=
  ∀ q ∈ F, deg d q ∨ ∃ r ∈ T, deg d (sub q r)

variable {d : Nat} {P : Family → Prop} {B T F : Family} {p : Poly}

theorem residue {q r} (b : deg (d+1) q) (s : deg d (sub q r)) (h) :
    deg d (sub (shift q h) r) := by
  have u := add (b h) s
  rw [show sub (shift q h) r = (fun x => diff q h x + sub q r x) by
    funext;simp only [diff,sub];omega]
  exact u

theorem retain (e : deg d p) (a : small (d+1) F)
    (b : inside d T B F) (n) :
    inside d T (crop B p n) (crop F p n) := by
  intro f g
  obtain ⟨q,w,z,h,l,rfl⟩ := member.mp g
  rcases b _ w with s|⟨r,m,u⟩
  · exact .inl (member.mpr ⟨q,s,z,h,l,rfl⟩)
  refine .inr ⟨r,m,?_⟩
  rw [show sub (sub (shift q h) p) r = sub (sub (shift q h) r) p by
    funext;simp only [sub];omega]
  exact minus (residue (a q w) u h) e

theorem strip (a : small (d+1) F) (e : small 0 B)
    (b : inside d (p::T) B F) (n) :
    covered d (T.map (fun r => sub r p)) (crop F p n) := by
  intro f g
  obtain ⟨q,w,z,h,_,rfl⟩ := member.mp g
  obtain ⟨r,m,u⟩ := (b _ w).resolve_left (fun s => z (e q s))
  have v := residue (a q w) u h
  rcases List.mem_cons.mp m with rfl|l
  · exact .inl v
  refine .inr ⟨_,List.mem_map.mpr ⟨r,l,rfl⟩,?_⟩
  rw [show sub (sub (shift q h) p) (sub r p) = sub (shift q h) r by
    funext;simp only [sub];omega]
  exact v

theorem principle (d) (P) (u : Rule d P) (F) (a : small d F) : P F := by
  induction d generalizing F P with
  | zero => exact u.base F a
  | succ d ih =>
    have cls (k) (T : Family) (len : T.length = k) (e : small (d+1) T) :
        ∀ A, small (d+1) A → covered d T A → P A := by
      induction k using Nat.strongRecOn generalizing T with
      | ind k fold =>
        have base (B : Family) (l : small 0 B) : aux d P T B := by
          intro A high r
          cases T with
          | nil =>
            exact u.base A (fun q m => l q ((r q m).resolve_right (by simp)))
          | cons p T =>
            simp only [List.length_cons] at len
            obtain ⟨v,w⟩ := List.forall_mem_cons.mp e
            apply u.raise A high p v
            intro n
            exact fold T.length (by omega) (T.map (fun r => sub r p)) (by simp) (fun q h => by
              obtain ⟨s,t,rfl⟩ := List.mem_map.mp h
              exact minus (w s t) v) _ (closed high v n) (strip high l r n)
        have recu : Rule d (aux d P T) := by
          refine ⟨base,?_⟩
          intro B b p z g A high r
          exact u.raise A high p (next z) (fun n =>
            g n _ (closed high (next z) n) (retain z high r n))
        intro A high s
        let V := A.filter (fun q => decide (deg d q))
        have v : small d V := fun _ t => of_decide_eq_true (List.mem_filter.mp t).2
        apply ih _ recu V v A high
        intro q t
        exact (s q t).imp_left (fun l => List.mem_filter.mpr ⟨t,decide_eq_true l⟩)
    apply cls F.length F rfl a F a
    intro q h
    exact .inr ⟨q,h,by rw [show sub q q = nilp by funext; simp [sub,nilp]]; exact zero d⟩

end PET

end
end TreeColors

/- ColorFocus.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace PET

variable {X : Type} {F : Family} {p : Poly}

def Fan (F : Family) (C : Int → X) (x : Int) (t : Nat) (c : X) :=
  ∀ q ∈ F, q ≠ nilp → C (x+q t) = c

def Win (F : Family) (C : Int → X) (W : List Int) (k : Nat) :=
  ∃ x ∈ W, ∃ t, 2 ≤ t ∧ t ≤ k ∧ Fan F C x t (C x)

def Finds (F : Family) := ∀ (X : Type) (L : List X),
  ∃ (W : List Int) (k : Nat), ∀ C : Int → X, (∀ z, C z ∈ L) → Win F C W k

def Many (F : Family) (r : Nat) (C : Int → X) (W : List Int) (k : Nat) :=
  ∃ x ∈ W, ∃ l : List X, l.Nodup ∧ l.length = r ∧
    ∀ c ∈ l, ∃ t, 2 ≤ t ∧ t ≤ k ∧ Fan F C x t c

def offsets (F : Family) (W : List Int) (k : Nat) :=
  W.flatMap fun x => F.flatMap fun q => (List.range (k+1)).map (fun h => x + q h)

def expand (U W : List Int) (p : Poly) (m : Nat) :=
  U.flatMap fun y => W.flatMap fun x => (List.range (m+1)).map (fun r => y+x-p r)

theorem joins {U W m y x t} (a : y ∈ U) (b : x ∈ W) (e : t ≤ m) :
    y+x-p t ∈ expand U W p m :=
  List.mem_flatMap.mpr ⟨y,a,List.mem_flatMap.mpr
    ⟨x,b,List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),rfl⟩⟩⟩

theorem table {W k y s} {C : Int → X}
    (g : Fan (crop F p k) (fun u => (offsets F W k).map (fun w => C (u+w)))
      y s ((offsets F W k).map (fun w => C (y+w))))
    {x : Int} (a : x ∈ W) {q} (b : q ∈ F) (v : q ≠ nilp) {h} (e : h ≤ k) :
    C (y+x-p s + q (s+h)) = C (y+(x+q h)) := by
  let u := sub (shift q h) p
  have t : y+x-p s+q (s+h) = y+u s+(x+q h) := by
    unfold u sub shift
    omega
  rw [t]
  by_cases z : u = nilp
  · rw [z];simp [nilp]
  have l := g u (member.mpr ⟨q,b,v,h,e,rfl⟩) z
  exact List.map_inj_left.mp l _ (List.mem_flatMap.mpr ⟨x,a,List.mem_flatMap.mpr
    ⟨q,b,List.mem_map.mpr ⟨h,List.mem_range.mpr (by omega),rfl⟩⟩⟩)

theorem focus (originF : ∀ q ∈ F, q 0 = 0) (v : p 0 = 0)
    (step : ∀ k, Finds (crop F p k)) (L : List X) (r : Nat) :
    ∃ W k, ∀ C : Int → X, (∀ z, C z ∈ L) → Win F C W k ∨ Many F r C W k := by
  induction r with
  | zero =>
    exact ⟨[0],0,fun C _ => .inr ⟨0,by simp,[],by simp,rfl,by simp⟩⟩
  | succ r ih =>
    obtain ⟨W,k,b⟩ := ih
    let A := offsets F W k
    obtain ⟨U,m,a⟩ := step k (List X) (words L A.length)
    refine ⟨expand U W p m,m+k,?_⟩
    intro C col
    let D := fun y => A.map (fun w => C (y+w))
    have h (y) : D y ∈ words L A.length := by
      apply wordsMem (by simp [D])
      intro c j
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp j
      exact col _
    obtain ⟨y,e,s,t,l,g⟩ := a D h
    have keep (x) (u : x ∈ W) : y+x ∈ expand U W p m := by
      simpa only [v,Int.sub_zero] using joins (p:=p) e u (Nat.zero_le m)
    rcases b (fun x => C (y+x)) (fun _ => col _) with
      ⟨x,u,z,j,d,w⟩ | ⟨x,u,cs,f,len,o⟩
    · refine .inl ⟨_,keep x u,z,j,by omega,?_⟩
      intro q b p
      rw [Int.add_assoc]
      exact w q b p
    by_cases z : C (y+x) ∈ cs
    · obtain ⟨t,j,d,w⟩ := o _ z
      refine .inl ⟨_,keep x u,t,j,by omega,?_⟩
      intro q b p
      rw [Int.add_assoc]
      exact w q b p
    refine .inr ⟨_,joins e u l,C (y+x)::cs,List.nodup_cons.mpr ⟨z,f⟩,
      by rw [List.length_cons,len],?_⟩
    intro c b
    rcases List.mem_cons.mp b with rfl|j
    · refine ⟨s,t,by omega,?_⟩
      intro q h v
      simpa only [Nat.add_zero,originF q h,Int.add_zero] using
        table (C:=C) (F:=F) (p:=p) g u h v (Nat.zero_le k)
    obtain ⟨i,w,d,a⟩ := o _ j
    refine ⟨s+i,by omega,by omega,?_⟩
    intro q h v
    exact (table (C:=C) (F:=F) (p:=p) g u h v d).trans (a _ h v)

theorem trivial (e : ∀ q ∈ F, q = nilp) : Finds F := by
  intro X L
  exact ⟨[0],2,fun C _ => ⟨0,by simp,2,by decide,by decide,
    fun q b t => False.elim (t (e _ b))⟩⟩

theorem key {d} (e : small d F) : Finds F := by
  apply principle d _ _ F e
  constructor
  · exact fun _ t => trivial t
  intro A h p v step
  by_cases z : ∃ q ∈ A, q ≠ nilp
  · obtain ⟨q,u,t⟩ := z
    intro X L
    obtain ⟨W,k,b⟩ := focus (fun r l => origin (h _ l)) (origin v) step L (L.length+1)
    refine ⟨W,k,fun C f => ?_⟩
    rcases b C f with w|⟨x,_,l,n,r,g⟩
    · exact w
    have s : l.length ≤ L.length := by
      apply n.length_le_of_subset
      intro c a
      obtain ⟨i,_,_,d⟩ := g c a
      rw [← d _ u t]
      exact f _
    omega
  exact trivial (fun q l => Classical.byContradiction (fun w => z ⟨q,l,w⟩))

theorem powers (r : Nat) : Finds ((List.range r).map power) := by
  apply key (d:=r)
  intro p h
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp h
  exact widen (monomial _) (List.mem_range.mp u)

end PET

end
end TreeColors

/- ColorReserves.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Powers
open Blocks Maximal

theorem stretch {j k} (h : j ≤ k) (p : Pair) : points j p ⊆ points k p := by
  intro x e
  rcases List.mem_cons.mp e with rfl|l
  · exact List.mem_cons_self
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp l
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨i,List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp b) h),rfl⟩)

theorem recurrence {X : Type} (C : Nat → X) (L : List X) (h : ∀ j, C j ∈ L)
    (r k : Nat) : ∃ p : Pair, k ≤ p.1 ∧ 2 ≤ p.2 ∧ ∀ y ∈ points r p, C y = C p.1 := by
  obtain ⟨W,b,g⟩ := PET.powers r X L
  obtain ⟨m,u⟩ := Machine.boundOn W (fun x t => x.natAbs=t)
    (fun _ _ _ a b => a.symm.trans b)
  let off : Int := (m : Int) + (k : Int)
  obtain ⟨x,e,t,q,_,z⟩ := g (fun y => C (off+y).toNat) (fun _ => h _)
  have l := u x e _ rfl
  have pos : (k : Int) ≤ off + x := by unfold off;omega
  refine ⟨((off+x).toNat,t),by dsimp;omega,q,?_⟩
  intro y v
  rcases List.mem_cons.mp v with rfl|a
  · rfl
  obtain ⟨i,w,rfl⟩ := List.mem_map.mp a
  by_cases j : PET.power i = PET.nilp
  · have s := congrFun j t
    simp [PET.power,PET.nilp,← Int.natCast_pow] at s
    simp [s]
  have f := z _ (List.mem_map.mpr ⟨_,w,rfl⟩) j
  have a : off+(x+PET.power i t) = off+x+((t^(i+1) : Nat) : Int) := by
    rw [PET.power,Int.natCast_pow];omega
  dsimp only at f
  rw [a] at f
  dsimp
  rwa [show (off+x+((t^(i+1) : Nat) : Int)).toNat=(off+x).toNat+t^(i+1) by omega] at f

def Thick (p : SetN) := ∀ r, ∃ z : Pair, r ≤ z.1 ∧ 2 ≤ z.2 ∧ ∀ y ∈ points r z, p y
def needs : Collection := fun p => ¬Thick (opp p)

theorem avoid {l : List SetN} (e : From needs l) :
    ∃ k, ∀ i ≥ k, ∀ z : Pair, i ≤ z.1 → 2 ≤ z.2 →
      ∀ p ∈ l, ¬ (∀ x ∈ points i z, ¬p x) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨j,v⟩ := ih (fun _ h => e _ (List.mem_cons_of_mem _ h))
    obtain ⟨k,h⟩ := Classical.not_forall.mp (show ¬Thick (opp p) from e _ List.mem_cons_self)
    refine ⟨j+k,?_⟩
    intro i a z t s q b w
    rcases List.mem_cons.mp b with rfl|m
    · exact h ⟨z,by omega,s,fun x u => w _ (stretch (by omega : k ≤ i) z u)⟩
    exact v i (by omega) z t s q m w

theorem rich : ∃ U, Ultra U ∧ ∀ p, U p → Thick p := by
  have j : Joint needs := by
    intro l e n
    obtain ⟨k,v⟩ := avoid e
    let C := fun x => l.map (fun p => decide (p x))
    have f (x) : C x ∈ words [true,false] l.length :=
      wordsMem (by simp [C]) (fun i _ => by cases i <;> simp)
    obtain ⟨z,a,b,w⟩ := recurrence C _ f (n+k) (n+k)
    refine ⟨z.1,by omega,?_⟩
    intro p t
    apply Classical.byContradiction
    intro u
    apply v _ (by omega : k ≤ n+k) z a b p t
    intro x d g
    have q := List.map_inj_left.mp (w _ d) _ t
    rw [decide_eq_true g,decide_eq_false u] at q
    contradiction
  obtain ⟨U,u,g⟩ := extend j
  refine ⟨U,u,fun p v => ?_⟩
  apply Classical.byContradiction
  intro q
  apply u.clean v (g (a:=opp p) ?_)
  intro h
  apply q
  intro k
  obtain ⟨z,a,b,w⟩ := h k
  exact ⟨z,a,b,fun _ e => Classical.byContradiction (w _ e)⟩

end Powers

end
end TreeColors

/- ColorConstellation.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Powers
open Blocks

abbrev Zone (U : Collection) := {p : SetN // U p}

def remain (R : Nat → Nat → Prop) (p : SetN) (l : List Nat) : SetN :=
  fun y => p y ∧ ∀ x ∈ l, R x y

theorem infinite {n} {C : Dye} (b : ∀ x y, C x y < n) :
    ∃ s : Nat → Pair, ∃ c, (∀ i, 2 ≤ (s i).2) ∧
      ∀ i j, i < j → ∀ x ∈ points (n+i) (s i), ∀ y ∈ points (n+j) (s j), x < y ∧ C x y = c := by
  obtain ⟨U,u,r⟩ := rich
  have f (x) := fiber u (C x) (b x)
  obtain ⟨c,_,a⟩ := fiber u (fun x => choose (f x)) (fun x => (choose_spec (f x)).1)
  let R := fun x y => x < y ∧ C x y = c
  have g : U (fun x => U (R x)) := by
    apply u.up a
    intro x e
    have y := (choose_spec (f x)).2
    rw [e] at y
    exact u.meet (u.tail (x+1)) y
  have step (i : Nat) (p : Zone U) : ∃ q : Pair, 2 ≤ q.2 ∧
      (∀ x ∈ points (n+i) q, p.val x) ∧ U (remain R p.val (points (n+i) q)) := by
    obtain ⟨q,_,e,t⟩ := r _ (u.meet p.property g) (n+i)
    refine ⟨q,e,fun x h => (t x h).1,?_⟩
    have d : From U ((points (n+i) q).map R) := by
      intro v h
      obtain ⟨x,l,rfl⟩ := List.mem_map.mp h
      exact (t x l).2
    exact u.up (u.meet p.property (u.hit d))
      (fun y h => ⟨h.1,fun x v => h.2 _ (List.mem_map.mpr ⟨x,v,rfl⟩)⟩)
  let A : Nat → Zone U := Nat.rec ⟨fun _ => True,u.all (fun _ => trivial)⟩
    (fun i p => ⟨_,(choose_spec (step i p)).2.2⟩)
  let s := fun i => choose (step i (A i))
  have ok (i) : 2 ≤ (s i).2 ∧ ∀ x ∈ points (n+i) (s i), (A i).val x :=
    ⟨(choose_spec (step i _)).1,(choose_spec (step i _)).2.1⟩
  have down (i y) : (A (i+1)).val y →
      (A i).val y ∧ ∀ x ∈ points (n+i) (s i), R x y := fun h => h
  refine ⟨s,c,fun i => (ok i).1,?_⟩
  intro i j w x h y t
  have keep (v : i+1 ≤ j) : (A j).val y → (A (i+1)).val y := by
    clear w t
    induction v with
    | refl => exact id
    | step k ih => exact fun a => ih (down _ _ a).1
  exact (down i _ (keep w ((ok j).2 _ t))).2 _ h

def has (n N : Nat) (C : Ramsey.Paint) := present n N (fun x y => C [x,y])

theorem uniform {n} (p : 0 < n) : ∃ N, all n N := by
  have e : FiniteDye.Bad n (has n) 0 := by
    refine ⟨fun _ => 0,fun _ => p,?_⟩
    rintro ⟨s,c,h,_⟩
    exact Nat.not_lt_zero _ ((h 0 (by omega)).2 _ List.mem_cons_self)
  have lim (C : Ramsey.Paint) (h : ∀ w, C w < n) :
      ∃ b, ∃ W : List Alphabet.Word, ∀ M ≥ b, ∀ D : Ramsey.Paint,
        (∀ w ∈ W, C w = D w) → has n M D := by
    obtain ⟨s,c,a,o⟩ := infinite (C:=fun x y => C [x,y]) (fun _ _ => h _)
    let r := n+(s 0).1+2
    let L := (List.range r).flatMap (fun i => points (n+i) (s i))
    obtain ⟨b,u⟩ := Machine.boundOn L (fun x t => x = t) (fun _ _ _ a b => a.symm.trans b)
    have le (i) (w : i < r) (x) (m : x ∈ points (n+i) (s i)) : x ≤ b :=
      u _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr w,m⟩) _ rfl
    refine ⟨b+1,words (List.range (b+1)) 2,?_⟩
    intro M k D g
    refine ⟨s,c,fun i w => ⟨a i,fun x m => Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (le i w x m)) k⟩,?_⟩
    intro i j t w x l y m
    have v := o i j t x l y m
    have z : [x,y] ∈ words (List.range (b+1)) 2 := by
      have vx := le i (Nat.lt_trans t w) x l
      have vy := le j w y m
      exact wordsMem (Nat.le_refl _) (by simp;omega)
    exact ⟨v.1,(g _ z).symm.trans v.2⟩
  have v := FiniteDye.eventual p (has n) lim e
  refine ⟨peak (FiniteDye.Bad n (has n))+1,?_⟩
  intro D h
  apply Classical.byContradiction
  intro q
  let C := fun l : List Nat => D (l.getD 0 0) (l.getD 1 0)
  exact Nat.not_succ_le_self _ (v.2 _ ⟨C,fun _ => h _ _,q⟩)

theorem least {n} (p : 0 < n) : all n (size n) ∧ ∀ k, all n k → size n ≤ k :=
  minimumSpec (uniform p)

theorem obstruction {n} (p : 0 < n) : Ramsey.run n 2 n + 2^n < size n := by
  obtain ⟨C,b,o⟩ := (Ramsey.exactRun (n:=n) (by decide : 0 < 2) p).1
  obtain ⟨s,c,z,h⟩ := (least p).1 (fun x y => C [x,y]) (fun _ _ => b _)
  let k := n+(s 0).1+2
  have large (i) (w : i<k) : (s i).1 + 2^n < size n := by
    obtain ⟨a,g⟩ := z i w
    have d : (s i).1 + (s i).2^n ∈ points (n+i) (s i) := by
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n-1,List.mem_range.mpr (by omega),
        by rw [show n-1+1=n by omega]⟩)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_left a n) _) (g _ d)
  have sm (i) (w : i<k) : (s i).1 < size n := Nat.lt_of_le_of_lt
    (Nat.le_add_right ..) (large i w)
  let f := fun i => if i < k then (s i).1 else size n+i
  have ft (i) (a : i<k) : f i = (s i).1 := ite_eq_left a
  have m : Increases f := by
    intro i j t
    by_cases e : j < k
    · rw [ft _ (by omega),ft _ e]
      exact (h i j t e _ List.mem_cons_self _ List.mem_cons_self).1
    have w : f j = size n+j := ite_eq_right e
    rw [w]
    unfold f
    split
    next a => have l := sm i a;omega
    omega
  have l : Ramsey.demand n 2 f = k := by
    rw [Ramsey.demand,ft _ (by unfold k;omega)]
  apply Nat.lt_of_not_ge
  intro u
  apply o
  refine ⟨f,m,?_,c,?_⟩
  · rw [l,ft _ (by unfold k;omega)]
    have := large (k-1) (by unfold k;omega)
    omega
  intro g inc e
  rw [l] at e
  change g 1 < k at e
  have v := inc (by decide : 0 < 1)
  change C [f (g 0),f (g 1)] = c
  rw [ft _ (by omega),ft _ e]
  exact (h _ _ v e _ List.mem_cons_self _ List.mem_cons_self).2

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < size n := by
  have r := Reactor.payoff h
  have w := Vectors.lower n n
  have d := Ramsey.fromVector (n:=n) (by omega : 0 < n) (by decide : 2 ≤ 2)
  have f := Nat.lt_of_le_of_lt (Nat.le_add_right ..) (obstruction (by omega : 0 < n))
  omega

end Powers

theorem fortyNinthLarge : 256 ≤ fortyNinthEntry :=
  Nat.le_trans fortyEighthLarge (Nat.le_of_lt fortyNinthWins)

namespace PlotScale
theorem fiftiethJump : unit fortyNinthEntry < fiftiethEntry :=
  Powers.lower (Nat.le_trans (by decide) fortyNinthLarge)
end PlotScale

theorem fiftiethWins : fortyNinthEntry < fiftiethEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyNinthLarge)) PlotScale.fiftiethJump

end
end TreeColors

/- ColorSensors.lean -/
namespace TreeColors
noncomputable section
namespace Sensors
open Suite Query Lot

abbrev Test := Nat → Bool
abbrev Panel := List Test
def distance (L : Panel) (x y : Nat) := tally L (fun f => f x ≠ f y)
def same (n x y : Nat) :=
  ∀ f, Allowed n f → ∀ z : Nat, f (z+x).testBit = f (z+y).testBit
def reliable (n : Nat) (L : Panel) :=
  ∀ x y, 2*distance L x y ≤ L.length → same n x y

def size (n) := minimum (fun k => ∃ L, reliable n L ∧ L.length = k)

end Sensors

def fiftyFirstEntry := Sensors.size fiftiethEntry

namespace Sensors
open Suite Lot

theorem visible {n x y} (s : x ≤ y) (h : same n x y) : 2^horizon n ∣ y-x := by
  apply (Dial.silence n (y-x)).mp
  intro f e z
  have v := Dial.times (Dial.quiet (Nat.dvd_refl (2^horizon n))) x f e
  have t := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0 < 2) (n:=horizon n))
  have o := h _ e (z+2^horizon n*x-x)
  rw [show z+2^horizon n*x-x+x=z+2^horizon n*x by omega,
    show z+2^horizon n*x-x+y=(z+(y-x))+2^horizon n*x by omega,v,v] at o
  exact o.symm

theorem residue {n x y} (v : x%2^horizon n = y%2^horizon n) : same n x y := by
  intro f e z
  apply universal n _ e
  apply Dial.equalMod.mpr
  rw [Nat.add_mod,Nat.add_mod z y,v]

theorem apart {n x y} (a : x < 2^horizon n) (b : y < 2^horizon n)
    (g : same n x y) : x = y := by
  rcases Nat.lt_trichotomy x y with u|u|u
  · have w := Nat.le_of_dvd (by omega : 0 < y-x) (visible (Nat.le_of_lt u) g)
    omega
  · exact u
  have v : same n y x := fun f e z => (g f e z).symm
  have w := Nat.le_of_dvd (by omega : 0 < x-y) (visible (Nat.le_of_lt u) v)
  omega

def simplex : Nat → Panel
  | 0 => [fun _ => false]
  | k+1 =>
    (simplex k).map (fun f x => f (x/2)) ++
    (simplex k).map (fun f x => (x.testBit 0) ^^ f (x/2))

theorem begins (k) : ∃ L : Panel, simplex k = (fun _ => false)::L ∧ L.length+1 = 2^k := by
  induction k with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ k ih =>
    obtain ⟨L,t,e⟩ := ih
    rw [simplex,t,List.map_cons,List.cons_append]
    refine ⟨_,rfl,?_⟩
    simp only [List.length_append,List.length_map,List.length_cons,Nat.pow_succ]
    omega

theorem dist (k x y) (h : x%2^k ≠ y%2^k) : 2*distance (simplex k) x y = 2^k := by
  induction k generalizing x y with
  | zero => rw [Nat.pow_zero] at h;omega
  | succ k ih =>
    unfold distance
    rw [simplex,tallyDouble,tallyMap,tallyMap]
    by_cases s : x.testBit 0 = y.testBit 0
    · have t : x/2%2^k ≠ y/2%2^k := by
        intro g
        apply h
        apply Dial.equalMod.mp
        rintro (_|i) b
        · exact s
        rw [Nat.testBit_succ,Nat.testBit_succ]
        exact Dial.equalMod.mpr g _ (by omega)
      have u := ih _ _ t
      unfold distance at u
      have m (a b c : Bool) : ((a ^^ b) ≠ (a ^^ c)) = (b ≠ c) := by
        cases a <;> cases b <;> cases c <;> simp
      simp only [s,m,Nat.pow_succ]
      omega
    rw [tally,tally,← sumAdd]
    apply Eq.trans (b := 2 * sum (simplex k) (fun _ => 1))
    · apply congrArg (fun f => 2 * sum (simplex k) f)
      funext f
      dsimp only
      have z (a b c d : Bool) (v : a ≠ b) :
          (a ^^ c) ≠ (b ^^ d) ↔ c = d := by
        cases a <;> cases b <;> cases c <;> cases d <;> simp_all
      simp only [z _ _ _ _ s]
      split <;> grind
    rw [Wire.const]
    obtain ⟨L,v,e⟩ := begins k
    rw [v,List.length_cons,Nat.mul_one,e,Nat.pow_succ,Nat.mul_comm]

theorem enough (n) : ∃ L, reliable n L ∧ L.length+1 = 2^horizon n := by
  obtain ⟨L,v,e⟩ := begins (horizon n)
  refine ⟨L,?_,e⟩
  intro x y h
  apply residue
  apply Classical.byContradiction
  intro q
  have u := dist _ _ _ q
  rw [v] at u
  simp only [distance,tally,sumStep,ne_eq,not_true_eq_false,ite_false,Nat.zero_add] at u h
  omega

end Sensors

end
end TreeColors

/- ColorPlotkin.lean -/
namespace TreeColors
noncomputable section
namespace Sensors
open Lot Suite

def pairs (m : Nat) (f : Nat → Nat → Nat) :=
  sum (List.range m) (fun i => sum (List.range m) (f i))

def weight (f : Test) (b : Bool) (m : Nat) :=
  sum (List.range m) (fun i => if f i = b then 1 else 0)

def scores (L : Panel) := fun x y => 2*distance L x y

theorem binary (m) (f : Test) : weight f true m + weight f false m = m := by
  rw [weight,weight,← sumAdd]
  have v : (fun i => (if f i = true then 1 else 0) + (if f i = false then 1 else 0)) =
      fun _ => (1:Nat) := by
    funext i;cases f i <;> rfl
  simp only [v,Wire.const,List.length_range,Nat.mul_one]

theorem products (m) (f : Test) :
    pairs m (scores [f]) = 4*(weight f true m)*(weight f false m) := by
  let r := List.range m
  have u (i) :
      sum r (scores [f] i) =
      (if f i = true then 1 else 0) * (weight f false m * 2) +
      (if f i = false then 1 else 0) * (weight f true m * 2) := by
    cases e : f i with
    | true =>
      simp only [ite_true,Bool.true_eq_false,ite_false,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
      rw [weight,← sumMul]
      apply congrArg (sum r)
      funext j
      simp [scores,distance,tally,Lot.sum,e]
      cases f j <;> simp
    | false =>
      simp only [ite_true,Bool.false_eq_true,ite_false,Nat.one_mul,Nat.zero_mul,Nat.zero_add]
      rw [weight,← sumMul]
      apply congrArg (sum r)
      funext j
      simp [scores,distance,tally,Lot.sum,e]
      cases f j <;> simp
  change sum r (fun i => sum r (scores [f] i)) = _
  rw [show (fun i => sum r (scores [f] i)) =
    (fun i => (if f i = true then 1 else 0) * (weight f false m * 2) +
    (if f i = false then 1 else 0) * (weight f true m * 2)) by funext;apply u]
  rw [sumAdd,sumMul,sumMul]
  change weight f true m * (weight f false m * 2) +
    weight f false m * (weight f true m * 2) = _
  grind

theorem pairSum (m) (f g : Nat → Nat → Nat) :
    pairs m (fun x y => f x y + g x y) = pairs m f + pairs m g := by
  simp only [pairs,sumAdd]

theorem line (m) (f : Test) :
    pairs m (scores [f]) ≤ m*m ∧
      (pairs m (scores [f]) = m*m → weight f true m = weight f false m) := by
  rw [products]
  have g := binary m f
  generalize weight f true m = x at g ⊢
  generalize weight f false m = y at g ⊢
  rcases Nat.le_total x y with h|h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    subst m
    have s : r=0 ∨ 0 < r*r := by
      by_cases v : r=0
      · exact .inl v
      exact .inr (Nat.mul_pos (by omega) (by omega))
    grind
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  subst m
  have s : r=0 ∨ 0 < r*r := by
    by_cases v : r=0
    · exact .inl v
    exact .inr (Nat.mul_pos (by omega) (by omega))
  grind

theorem budget (m) (L : Panel) :
    pairs m (scores L) ≤ L.length*(m*m) ∧ (pairs m (scores L) = L.length*(m*m) →
      ∀ f ∈ L, weight f true m = weight f false m) := by
  induction L with
  | nil =>
    have t (i) : scores [] i = fun _ => 0 := by
      funext; simp [scores,distance,tally,sum]
    simp [pairs,t,Wire.const]
  | cons f L ih =>
    have e : scores (f::L) = fun x y => scores [f] x y + scores L x y := by
      funext x y
      simp [scores,distance,tally,sum,Nat.mul_add]
    rw [e,pairSum,List.length_cons,Nat.succ_mul]
    have t := line m f
    refine ⟨by omega,?_⟩
    intro z r h
    rcases List.mem_cons.mp h with rfl|h
    · exact t.2 (by omega)
    exact ih.2 (by omega) _ h

def diag (k x y : Nat) := if x = y then k else 0

theorem face {x m} (e : x < m) (k) : sum (List.range m) (diag k x) = k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ,Wire.join,sumStep]
    by_cases t : x < m
    · rw [ih t,diag,ite_eq_right (Nat.ne_of_lt t)]
      simp [sum]
    have z : sum (List.range m) (diag k x) = 0 := by
      have v : (List.range m).map (diag k x) = (List.range m).map (fun _ => 0) := by
        apply List.map_inj_left.mpr
        intro i h
        rw [diag,ite_eq_right (by have := List.mem_range.mp h;omega)]
      change ((List.range m).map (diag k x)).sum = _
      rw [v]
      exact (Wire.const _ 0).trans (Nat.mul_zero _)
    rw [z,diag,ite_eq_left (by omega)]
    simp [sum]

theorem diagonal (m k) : pairs m (diag k) = m*k := by
  have v : (List.range m).map (fun x => sum (List.range m) (diag k x)) =
      (List.range m).map (fun _ => k) :=
    List.map_inj_left.mpr (fun _ e => face (List.mem_range.mp e) _)
  unfold pairs
  exact (congrArg List.sum v).trans ((Wire.const _ _).trans (by simp))

end Sensors

end
end TreeColors

/- ColorRigidity.lean -/
namespace TreeColors
noncomputable section
namespace Sensors
open Lot Suite PlotScale

theorem equality {f g : Nat → Nat} (m) (h : ∀ i, i < m → f i ≤ g i) :
    sum (List.range m) f ≤ sum (List.range m) g ∧
    (sum (List.range m) f = sum (List.range m) g → ∀ i, i < m → f i = g i) := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    have e := ih (fun i p => h i (by omega))
    have t := h m (Nat.lt_succ_self m)
    rw [List.range_succ,Wire.join,Wire.join,sumStep,sumStep,
      show sum [] f = 0 by rfl,show sum [] g = 0 by rfl]
    refine ⟨by omega,?_⟩
    intro b i l
    by_cases s : i=m
    · subst i;omega
    exact e.2 (by omega) i (by omega)

theorem bound {m k} (G : Nat → Nat → Nat) (e : ∀ x, x < m → ∀ y, y < m → k ≤ G x y) :
    m*(m*k) ≤ pairs m G ∧
      (m*(m*k) = pairs m G → ∀ x, x < m → ∀ y, y < m → k = G x y) := by
  have u (x) (h : x < m) := equality (f:=fun _ => k) (g:=G x) m (e x h)
  have z := equality (f:=fun _ => sum (List.range m) (fun _ => k))
    (g:=fun x => sum (List.range m) (G x)) m (fun i v => (u _ v).1)
  rw [Wire.const,List.length_range,Wire.const,List.length_range] at z
  refine ⟨z.1,fun h x r => (u x r).2 ?_⟩
  rw [Wire.const,List.length_range]
  exact z.2 h x r

variable {n m : Nat} {L : Panel}

def bill (L : Panel) (x y : Nat) := scores L x y + diag (L.length+1) x y

theorem account (m : Nat) (L) :
    pairs m (bill L) = pairs m (scores L) + m*(L.length+1) := by
  unfold bill
  rw [pairSum,diagonal]

theorem owes (h : reliable n L) :
    ∀ x, x < 2^horizon n → ∀ y, y < 2^horizon n → L.length+1 ≤ bill L x y := by
  intro x a y b
  rw [bill,diag]
  split
  · exact Nat.le_add_left ..
  next u =>
    rw [Nat.add_zero]
    exact Nat.lt_of_not_ge (fun v => u (apart a b (h x y v)))

theorem necessary (h : reliable n L) : 2^horizon n ≤ L.length+1 := by
  let m := 2^horizon n
  have l := (bound _ (owes h)).1
  rw [account] at l
  have u := (budget m L).1
  change m*(m*(L.length+1)) ≤ pairs m (scores L)+m*(L.length+1) at l
  have v : m*m ≤ m*(L.length+1) := by grind
  exact Nat.le_of_mul_le_mul_left v (Nat.pow_pos (by decide))

theorem sharp (n) :
    (∃ L, reliable n L ∧ L.length = size n) ∧ size n+1 = 2^horizon n := by
  obtain ⟨L,h,e⟩ := enough n
  obtain ⟨⟨T,a,t⟩,b⟩ := minimumSpec (P:=fun k => ∃ S, reliable n S ∧ S.length=k)
    ⟨_,_,h,rfl⟩
  have u : size n ≤ L.length := b _ ⟨_,h,rfl⟩
  change T.length = size n at t
  have v := necessary a
  exact ⟨⟨T,a,t⟩,by omega⟩

theorem rigid (h : reliable n L) (e : L.length = size n) :
    let m := 2^horizon n
    (∀ f ∈ L, weight f true m = weight f false m) ∧
      ∀ x, x < m → ∀ y, y < m → x ≠ y → scores L x y = m := by
  let t := 2^horizon n
  have b : L.length+1 = t := by rw [e];exact (sharp _).2
  obtain ⟨l,z⟩ := bound _ (owes h)
  have u := budget t L
  have q : t*(t*(L.length+1)) = pairs t (scores L)+t*(L.length+1) ∧
      pairs t (scores L) = L.length*(t*t) := by
    rw [account] at l
    change t*(t*(L.length+1)) ≤ pairs t (scores L)+t*(L.length+1) at l
    have g := u.1
    have v : t*(t*(L.length+1)) = L.length*(t*t)+t*(L.length+1) := by
      rw [← b];grind
    omega
  refine ⟨u.2 q.2,?_⟩
  intro x a y r ne
  have v := z (q.1.trans (account t L).symm) x a y r
  rw [bill,diag,ite_eq_right ne,Nat.add_zero] at v
  exact v.symm.trans b

theorem huge {n} (h : 64 ≤ n) : 2^(2^repeatOp unit (Machine.best n) n) < size n := by
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have q := Dial.span h
  have v := Intervals.exponential (by omega : 4 ≤ n) g (Machine.best n-1)
  rw [show Machine.best n-1+1 = Machine.best n by omega] at v
  have u := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2^repeatOp unit (Machine.best n) n + 2 ≤ horizon n by omega)
  rw [← (sharp n).2,Nat.pow_add] at u
  have d : 0 < 2^(2^repeatOp unit (Machine.best n) n) := Nat.pow_pos (by decide)
  omega

theorem lower {n} (h : 64 ≤ n) : repeatOp unit (Machine.best n) n < size n :=
  Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans Nat.lt_two_pow_self (huge h))

end Sensors

theorem fiftiethLarge : 256 ≤ fiftiethEntry :=
  Nat.le_trans fortyNinthLarge (Nat.le_of_lt fiftiethWins)

namespace PlotScale
theorem fiftyFirstJump : repeatOp unit (Machine.best fiftiethEntry) fiftiethEntry < fiftyFirstEntry :=
  Sensors.lower (Nat.le_trans (by decide) fiftiethLarge)
end PlotScale

theorem fiftyFirstWins : fiftiethEntry < fiftyFirstEntry := by
  have h := fiftiethLarge
  have b : fiftiethEntry < Machine.best fiftiethEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fiftiethEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fiftiethEntry))
    PlotScale.fiftyFirstJump

end
end TreeColors

/- ColorPlans.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Plans

abbrev Rel (X : Type) := X → X → Prop
def tag {X} (R : Rel X) : Rel (Bool × X) :=
  fun a b => a.1 = b.1 ∧ R a.2 b.2

def answer {X} (u : Bool) (R : Rel X) : Rel (List X) :=
  if u then fun a b => ∀ y ∈ b, ∃ x ∈ a, R x y
  else fun a b => ∀ x ∈ a, ∃ y ∈ b, R x y

def Plan : Nat → Type
  | 0 => Nat
  | d+1 => List (Bool × Plan d)

def matchesAt : (d : Nat) → Bool → Rel (Plan d)
  | 0,_ => fun a b : Nat => a ≤ b
  | d+1,u => answer u (tag (matchesAt d (!u)))

def allowed : (d : Nat) → Nat → Plan d → Prop
  | 0,t => fun x : Nat => x ≤ t
  | d+1,t => fun l : List (Bool × Plan d) =>
      l ≠ [] ∧ l.length ≤ t ∧ ∀ a ∈ l, allowed d t a.2

def run (n) := record (matchesAt (n+1) true) (fun i => allowed (n+1) (n+i))

end Plans

def fiftySecondEntry := Plans.run fiftyFirstEntry

namespace Plans
open Ramsey

def drop (s : Rate) := fun i => s (i+1)
def localAt {X} (k : Nat) (A : Rate → X) :=
  ∀ s t, Agree k s t → A s = A t
def Arrays {X} (R : Rel X) :=
  ∀ k (A : Rate → X), localAt k A → ∃ s, Increases s ∧ R (A s) (A (drop s))

theorem inevitable {X} {R : Rel X} (h : Arrays R) : Inevitable R := by
  intro x
  obtain ⟨s,a,g⟩ := h 1 (fun y => x (y 0))
    (fun _ _ e => congrArg x (e 0 (by decide)))
  exact ⟨_,_,a (by decide : 0 < 1),g⟩

theorem naturals : Arrays (fun x y : Nat => x ≤ y) := by
  intro k A _
  apply Classical.byContradiction
  intro bad
  let b := fun i : Nat => A (fun j => j+i)
  have z (i) : b (i+1) < b i := by
    apply Nat.lt_of_not_ge
    intro u
    have t : drop (fun j => j+i) = fun j => j+(i+1) := by
      funext; dsimp only [drop];omega
    exact bad ⟨fun j => j+i,fun _ _ g => Nat.add_lt_add_right g _,by rw [t];exact u⟩
  have e (i) : b i + i ≤ b 0 := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => have := z i;omega
  have := e (b 0+1)
  omega

variable {X : Type} {R : Rel X}
theorem tagged (h : Arrays R) : Arrays (tag R) := by
  intro k A e
  let C : Ramsey.Paint := fun w => (A (fun i => w.getD i 0)).1.toNat
  have b (w) : C w < 2 := by unfold C;cases (A _).1 <;> decide
  obtain ⟨f,a,c,g⟩ := infinite k 2 C b
  have paint (s) (u : Increases s) : (A (f ∘ s)).1.toNat = c := by
    have t := g s u
    unfold C at t
    rwa [e _ (f ∘ s) (fun i l => KeySet.atIndex _ l)] at t
  obtain ⟨s,u,v⟩ := h k (fun z => (A (f ∘ z)).2) (fun x y d => congrArg Prod.snd
    (e _ _ (fun i l => congrArg f (d i l))))
  have t := (paint _ u).trans (paint (drop s)
    (fun _ _ l => u (Nat.succ_lt_succ l))).symm
  refine ⟨f ∘ s,compose a u,?_,v⟩
  have z (b c : Bool) (x : b.toNat=c.toNat) : b=c := by cases b <;> cases c <;> simp_all
  exact z _ _ t

def missing (u : Bool) (R : Rel X) (l m : List X) (z : X) :=
  if u then z ∈ m ∧ ∀ a ∈ l, ¬ R a z else z ∈ l ∧ ∀ b ∈ m, ¬ R z b

theorem point [Inhabited X] (u : Bool) (R : Rel X) (l m) :
    ∃ z, ¬ answer u R l m → missing u R l m z := by
  by_cases e : answer u R l m
  · exact ⟨default,fun d => False.elim (d e)⟩
  cases u
  · simp only [answer,Bool.false_eq_true,ite_false] at e
    obtain ⟨x,v⟩ := Classical.not_forall.mp e
    exact ⟨x,fun _ => ⟨Classical.byContradiction (fun n => v (fun t => False.elim (n t))),
      fun b p g => v (fun _ => ⟨b,p,g⟩)⟩⟩
  simp only [answer,ite_true] at e
  obtain ⟨y,v⟩ := Classical.not_forall.mp e
  exact ⟨y,fun _ => ⟨Classical.byContradiction (fun n => v (fun t => False.elim (n t))),
    fun a p g => v (fun _ => ⟨a,p,g⟩)⟩⟩

theorem lift [Inhabited X] (h : Arrays R) (u) : Arrays (answer u R) := by
  intro k A e
  apply Classical.byContradiction
  intro bad
  let pick := fun l m => choose (point u R l m)
  let B := fun s => pick (A s) (A (drop s))
  have miss (s) (a : Increases s) : missing u R (A s) (A (drop s)) (B s) :=
    choose_spec (point u R _ _) (fun v => bad ⟨s,a,v⟩)
  have t : localAt (k+1) B := by
    intro s v q
    have f : Agree k (drop s) (drop v) := fun i p => q _ (Nat.succ_lt_succ p)
    unfold B
    rw [e _ _ f,e s v (fun i r => q i (by omega))]
  obtain ⟨s,a,o⟩ := h _ _ t
  have x := miss s a
  have y := miss (drop s) (fun _ _ w => a (Nat.succ_lt_succ w))
  cases u with
  | false => exact x.2 _ y.1 o
  | true => exact y.2 _ x.1 o

@[instance_reducible] def inhabitedPlan : (d : Nat) → Inhabited (Plan d)
  | 0 => ⟨(0 : Nat)⟩
  | _+1 => ⟨[]⟩

theorem arrays (d u) : Arrays (matchesAt d u) := by
  induction d generalizing u with
  | zero => exact naturals
  | succ d ih =>
    letI := inhabitedPlan d
    exact lift (tagged (ih (!u))) u

theorem choices (d t) : ∃ L : List (Plan d), ∀ p, allowed d t p → p ∈ L := by
  induction d with
  | zero => exact ⟨List.range (t+1),fun _ h => List.mem_range.mpr (Nat.lt_succ_of_le h)⟩
  | succ d ih =>
    obtain ⟨A,e⟩ := ih
    let B := A.map (Prod.mk false) ++ A.map (Prod.mk true)
    refine ⟨words B t,fun p h => wordsMem h.2.1 ?_⟩
    rintro ⟨_|_,y⟩ b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,e _ (h.2.2 _ b),rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,e _ (h.2.2 _ b),rfl⟩)

theorem optimum (n) :
    Peak (fun k => ∃ x, Avoid (matchesAt (n+1) true)
      (fun i => allowed (n+1) (n+i)) k x) (run n) := by
  letI := inhabitedPlan (n+1)
  exact recordExact (inevitable (arrays _ _)) (fun _ => choices _ _)

end Plans

end
end TreeColors

/- ColorBranches.lean -/
namespace TreeColors
noncomputable section
namespace Plans
open Vectors

def tree : (d : Nat) → Rate → Plan d
  | 0,x => x 0
  | d+1,x => [(false,tree d x),(true,tree d (fun i => x (2^d+i)))]

theorem fork {A} {R : Rel A} {x y v w} (u : Bool) :
    answer u (tag R) [(false,x),(true,y)] [(false,v),(true,w)] ↔ R x v ∧ R y w := by
  cases u <;> simp [answer,tag]

theorem reflect (d) (u) (x y) : matchesAt d u (tree d x) (tree d y) →
    ∀ i, i < 2^d → x i ≤ y i := by
  induction d generalizing u x y with
  | zero =>
    intro p i a
    have e : i=0 := by rw [Nat.pow_zero] at a;omega
    subst i
    exact p
  | succ d ih =>
    intro p i a
    rw [matchesAt,tree,tree] at p
    obtain ⟨l,r⟩ := (fork _).mp p
    by_cases h : i < 2^d
    · exact ih _ _ _ l i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.pow_succ] at a
    exact ih _ _ _ r j (by omega)

theorem tiny {k} (e : 2 ≤ k) (d) (x : Rate) (a : ∀ i, x i ≤ k) :
    allowed d k (tree d x) := by
  induction d generalizing x with
  | zero => exact a 0
  | succ d ih =>
    rw [allowed,tree]
    refine ⟨by simp,e,?_⟩
    intro b t
    rcases List.mem_cons.mp t with rfl|t
    · exact ih _ a
    obtain rfl := List.mem_singleton.mp t
    exact ih _ (fun i => a _)

def read {r} (x : Vec r) (i : Nat) := if h : i < r then x ⟨i,h⟩ else 0
def pack (d) (S : Stair.Basis (2^d)) : Plan (d+1) :=
  S.map (fun x => (false,tree d (read x)))

theorem cost {k d} {S : Stair.Basis (2^d)} (e : 2 ≤ k) (a : Stair.Small k S) :
    allowed (d+1) k (pack d S) := by
  rw [allowed,pack]
  refine ⟨by simp [a.1],by simpa using a.2.1,?_⟩
  intro p t
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp t
  apply tiny e
  intro i
  unfold read
  split
  · exact a.2.2 x b _
  exact Nat.zero_le _

theorem test {d} {S T : Stair.Basis (2^d)}
    (h : matchesAt (d+1) true (pack d S) (pack d T)) : Stair.Contains S T := by
  intro y e
  rw [matchesAt,pack,pack,answer,ite_eq_left rfl] at h
  obtain ⟨p,t,v⟩ := h _ (List.mem_map_of_mem e)
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp t
  refine ⟨x,b,fun i => ?_⟩
  have l := reflect d false (read x) (read y) v.2 i.val i.isLt
  simpa [read,i.isLt] using l

theorem payload {n} (h : 2 ≤ n) : Stair.run (2^n) n ≤ run n := by
  obtain ⟨x,g,a⟩ := (Stair.exactRun (2^n) n).1
  apply (optimum n).2
  exact ⟨fun i => pack n (x i),fun i l => cost (by omega) (g i l),
    fun i j e w t => a i j e w (test t)⟩

open PlotScale

def haul (n : Nat) := Stair.layer (2^n-4) n

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (haul n) n < run n := by
  let r := 2^n-4
  have t : n < 2^n := Nat.lt_two_pow_self
  have g : n ≤ Stair.layer r n := Nat.le_of_lt (Stair.grows r n h)
  have c : repeatOp unit (haul n) n ≤ Stair.layer 1 (Stair.layer r n) := iterMono h g _
  have d := Stair.higher (r:=1) (k:=r) (Nat.le_trans h g) (by unfold r;omega)
  have e : Stair.layer r (Stair.layer r n) ≤ Stair.layer (r+1) n :=
    Calculus.repeatBound (Stair.mono r) (fun _ u => Nat.le_of_lt (Stair.grows _ _ u))
      h (Nat.le_refl n) (by omega : 2 ≤ n)
  have f := Stair.dominate (r+1) n h
  rw [show 3+(r+1) = 2^n by unfold r;omega] at f
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans c (Nat.le_trans d e)) f)
    (payload (by omega))

end Plans

theorem fiftyFirstLarge : 256 ≤ fiftyFirstEntry :=
  Nat.le_trans fiftiethLarge (Nat.le_of_lt fiftyFirstWins)

namespace PlotScale
theorem fiftySecondJump :
    repeatOp unit (Plans.haul fiftyFirstEntry) fiftyFirstEntry < fiftySecondEntry :=
  Plans.lower (Nat.le_trans (by decide) fiftyFirstLarge)
end PlotScale

theorem fiftySecondWins : fiftyFirstEntry < fiftySecondEntry := by
  have h : 4 ≤ fiftyFirstEntry := Nat.le_trans (by decide) fiftyFirstLarge
  have u : 0 < Plans.haul fiftyFirstEntry := Nat.lt_trans (by omega) (Stair.grows _ _ h)
  exact Nat.lt_trans (PlotScale.steps h u) PlotScale.fiftySecondJump

end
end TreeColors

/- ColorReset.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Reset
open Vectors Lot

variable {d : Nat}
def plus (a b : Vec d) : Vec d := fun i => a i + b i
def empty : Vec d := fun _ => 0
def sumOf : List (Vec d) → Vec d
  | [] => empty
  | x::l => plus x (sumOf l)
def back (k) (a : Vec d) := ∀ i, 2^k ∣ a i
def free (k) (l : List (Vec d)) :=
  ∀ s : List (Vec d), s.Sublist l → s ≠ [] → ¬back k (sumOf s)

def read (d : Nat) : Nat → Nat → Nat → Prop
  | 0,t,u => u = t+1
  | r+1,t,u => ∃ (l : List (Vec d)) (a : Vec d),
      free t l ∧ ¬free t (a::l) ∧
      Rewrite.Path (fun i j => read d r (i+1) j) (l.length+1) t u

def last (n) := peak (read n n n)

end Reset

def fiftyThirdEntry := Reset.last fiftySecondEntry

namespace Reset
open Vectors Lot
variable {d : Nat}
def axis (i : Fin d) : Vec d := fun j => if j=i then 1 else 0
def norm (v : Vec d) := sum (List.finRange d) v

theorem unique {l : List (Fin d)} (h : l.Nodup) (i : Fin d) :
    sum l (axis i) = if i ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [sum]
  | cons j l ih =>
    have t := List.nodup_cons.mp h
    rw [sumStep,ih t.2,axis]
    simp only [List.mem_cons]
    split <;> split <;> split <;> grind

theorem mass (i : Fin d) : norm (axis i) = 1 := by
  rw [norm,unique (List.nodup_finRange _),ite_eq_left (List.mem_finRange i)]

theorem normAdd (a b : Vec d) : norm (plus a b) = norm a + norm b := sumAdd ..
theorem zeroNorm : norm (empty (d:=d)) = 0 := by
  unfold norm empty
  rw [Wire.const,Nat.mul_zero]

theorem take {v : Vec d} {i} (h : 0 < v i) : ∃ u, v = plus u (axis i) := by
  refine ⟨fun j => if j=i then v j-1 else v j,?_⟩
  funext j
  by_cases e : j = i
  · subst j;simp [plus,axis];omega
  simp [plus,axis,e]

def batch (d) := (List.finRange d).map axis

theorem across (i : Fin d) : sumOf (batch d) i = 1 := by
  have e (l : List (Fin d)) : sumOf (l.map axis) i = sum l (axis i) := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.map_cons,sumOf,plus,ih,sumStep];simp [axis,eq_comm]
  exact (e (List.finRange d)).trans (mass i)

def batches (d : Nat) : Nat → List (Vec d)
  | 0 => []
  | k+1 => batch d ++ batches d k

theorem together (l s : List (Vec d)) : sumOf (l++s) = plus (sumOf l) (sumOf s) := by
  induction l with
  | nil => funext;simp [sumOf,plus,empty]
  | cons a l ih =>
    rw [List.cons_append,sumOf,ih,sumOf]
    funext;simp [plus,Nat.add_assoc]

theorem counted (d k) : (batches d k).length = d*k ∧
    (∀ i, sumOf (batches d k) i = k) ∧ ∀ v ∈ batches d k, ∃ i, v i = 1 := by
  induction k with
  | zero => simp [batches,sumOf,empty]
  | succ k ih =>
    rw [batches,List.length_append,ih.1,together]
    refine ⟨by simp [batch,Nat.mul_succ,Nat.add_comm],?_,?_⟩
    · intro i;rw [plus,ih.2.1,across,Nat.add_comm]
    intro v h
    rcases List.mem_append.mp h with a|a
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
      exact ⟨i,by simp [axis]⟩
    exact ih.2.2 v a

theorem smaller {s l : List (Vec d)} (e : s.Sublist l) (i) : sumOf s i ≤ sumOf l i := by
  induction e with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left ..)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

theorem long (d t) : free t (batches d (2^t-1)) := by
  rintro (_|⟨v,l⟩) e p q
  · contradiction
  obtain ⟨_,u,g⟩ := counted d (2^t-1)
  obtain ⟨i,f⟩ := g _ (e.subset List.mem_cons_self)
  have r := smaller e i
  rw [u] at r
  have a : 0 < sumOf (v::l) i := by rw [sumOf,plus,f];omega
  have b := Nat.le_of_dvd a (q i)
  omega

theorem final (t) (l : List (Vec d)) : ¬free t (empty::l) := by
  intro h
  apply h [empty] (List.Sublist.cons_cons _ (List.nil_sublist _)) (by simp)
  intro i
  exact Nat.dvd_zero _

end Reset

end
end TreeColors

/- ColorDifferences.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Reset
open Vectors

abbrev Signal (d) := Vec d → Bool
variable {d : Nat}
def silent : Signal d := fun _ => false
def delta (a : Vec d) (f : Signal d) : Signal d := fun x => f (plus x a) ^^ f x
def applyAll : List (Vec d) → Signal d → Signal d
  | [],f => f
  | a::l,f => delta a (applyAll l f)

theorem swap (a b : Vec d) (f) :
    delta a (delta b f) = delta b (delta a f) := by
  funext x
  have e : plus (plus x a) b = plus (plus x b) a := by
    funext;simp [plus,Nat.add_right_comm]
  simp only [delta,e]
  cases f (plus x a) <;> cases f (plus x b) <;> simp

theorem cross (a : Vec d) (l) (f) : applyAll l (delta a f) = delta a (applyAll l f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [applyAll,ih,swap,applyAll]

theorem commute (a b : Vec d) (m) (f) :
    repeatOp (delta a) m (delta b f) = delta b (repeatOp (delta a) m f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatOp,ih,swap,repeatOp]

theorem flat (f : Signal d) (h : ∀ i, delta (axis i) f = silent) (a) :
    delta a f = silent := by
  suffices ∀ x, f (plus x a) = f x by funext;simp [delta,this,silent]
  intro x
  generalize e : norm a = k
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    by_cases t : ∃ i, 0 < a i
    · obtain ⟨i,v⟩ := t
      obtain ⟨u,rfl⟩ := take v
      rw [normAdd,mass] at e
      have q := congrFun (h i) (plus x u)
      simp [delta,silent] at q
      rw [show plus x (plus u (axis i)) = plus (plus x u) (axis i) by
        funext; simp [plus,Nat.add_assoc],q]
      exact ih (norm u) (by omega) _ rfl
    have u : plus x a = x := by
      funext i
      have y : a i = 0 := Nat.eq_zero_of_not_pos (fun j => t ⟨_,j⟩)
      simp [plus,y]
    rw [u]

def bound (b : Vec d) (f : Signal d) :=
  ∀ i, repeatOp (delta (axis i)) (b i+1) f = silent

theorem vanish {b : Vec d} {f} (h : bound b f) (l) (t : norm b < l.length) :
    applyAll l f = silent := by
  induction l generalizing b f with
  | nil => simp at t
  | cons a l ih =>
    rw [applyAll]
    apply flat
    intro i
    rw [← cross]
    by_cases s : 0 < b i
    · obtain ⟨v,rfl⟩ := take s
      rw [normAdd,mass,List.length_cons] at t
      apply ih (b:=v) _ (by omega)
      intro j
      have r := h j
      by_cases e : j=i
      · subst j
        rw [plus,axis,ite_eq_left rfl,turn] at r
        exact r
      rw [commute]
      rw [plus,axis,ite_eq_right e,Nat.add_zero] at r
      rw [r]
      rfl
    have z := h i
    rw [Nat.eq_zero_of_not_pos s] at z
    change delta (axis i) f = silent at z
    rw [z]
    have q (w : List (Vec d)) : applyAll w silent = silent := by
      induction w with
      | nil => rfl
      | cons a w v => rw [applyAll,v];rfl
    exact q l

def scale (a : Vec d) (m : Nat) : Vec d := fun i => m*a i

theorem twice (a : Vec d) (f) :
    delta a (delta a f) = delta (plus a a) f := by
  funext x
  have e : plus (plus x a) a = plus x (plus a a) := by funext;simp [plus,Nat.add_assoc]
  simp only [delta,e,Bool.xor_assoc]
  cases f (plus x a) <;> simp

theorem additive {A : Type} (g : A → A) (m n) (x) :
    repeatOp g (m+n) x = repeatOp g n (repeatOp g m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,repeatOp,ih,repeatOp]

theorem binary (a : Vec d) (t) (f) :
    repeatOp (delta a) (2^t) f = delta (scale a (2^t)) f := by
  induction t generalizing f with
  | zero => rw [show scale a (2^0) = a by funext;simp [scale]];rfl
  | succ t ih =>
    have e : scale a (2^t+2^t) = plus (scale a (2^t)) (scale a (2^t)) := by
      funext;simp [scale,plus,Nat.add_mul]
    rw [Nat.pow_succ,Nat.mul_two,additive,ih,ih,twice,e]

def pulse (t : Nat) : Signal d := fun x => decide (back t x)

theorem fixed (a : Vec d) (t) : repeatOp (delta a) (2^t) (pulse t) = silent := by
  rw [binary]
  funext x
  have e : back t (plus x (scale a (2^t))) ↔ back t x :=
    forall_congr' (fun i => (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ (a i))).symm)
  simp [delta,pulse,e,silent]

theorem whenNone (l : List (Vec d)) (f : Signal d) (x : Vec d)
    (h : ∀ s, s.Sublist l → f (plus x (sumOf s)) = false) : applyAll l f x = false := by
  induction l generalizing x with
  | nil =>
    have e := h [] (List.Sublist.refl _)
    rw [sumOf,show plus x empty = x by funext;simp [plus,empty]] at e
    exact e
  | cons a l ih =>
    have e : applyAll l f (plus x a) = false := by
      apply ih
      intro s p
      have r := h (a::s) (p.cons_cons _)
      rw [show plus (plus x a) (sumOf s) = plus x (plus a (sumOf s)) by funext;simp [plus,Nat.add_assoc]]
      exact r
    rw [applyAll,delta,e,ih x (fun s p => h s (p.cons a))]
    rfl

theorem odd {t} {l : List (Vec d)} (h : free t l) :
    applyAll l (pulse t) empty = true := by
  induction l with
  | nil => simp [applyAll,pulse,back,empty]
  | cons a l ih =>
    have q : applyAll l (pulse t) (plus empty a) = false := by
      apply whenNone
      intro s p
      have z := h (a::s) (p.cons_cons _) (by simp)
      rw [show plus empty a = a by funext;simp [plus,empty]]
      simp [pulse,show ¬back t (plus a (sumOf s)) from z]
    rw [applyAll,delta,q,ih (fun s p => h s (p.cons a))]
    rfl

theorem lengthBound {t} {l : List (Vec d)} (h : free t l) :
    l.length ≤ d*(2^t-1) := by
  have r : 0 < 2^t := Nat.two_pow_pos _
  have q : bound (fun _ : Fin d => 2^t-1) (pulse t) := by
    intro i
    rw [Nat.sub_add_cancel r]
    exact fixed _ _
  apply Nat.le_of_not_lt
  intro p
  have e := vanish q l (by simpa [norm,Wire.const] using p)
  have w := odd h
  rw [e] at w
  contradiction

end Reset

end
end TreeColors

/- ColorResetClock.lean -/
namespace TreeColors
noncomputable section
namespace Reset
open Vectors

def count (d t : Nat) := d*(2^t-1)+1
def clock (d : Nat) : Nat → Rate
  | 0 => fun t => t+1
  | r+1 => fun t => repeatOp (fun x => clock d r (x+1)) (count d t) t

theorem past (d r t) : t < clock d r t := by
  induction r generalizing t with
  | zero => exact Nat.lt_succ_self _
  | succ r ih =>
    rw [clock]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      (iterGE (f:=fun x => clock d r (x+1)) (fun x => Nat.lt_trans (Nat.lt_succ_self _) (ih _)) _ _)

theorem loop {f g : Rate} (step : ∀ a b, a ≤ b → f a ≤ g b) (grow : ∀ a, a < g a)
    {s t m k : Nat} (u : s ≤ t) (v : m ≤ k) : repeatOp f m s ≤ repeatOp g k t := by
  induction v with
  | refl =>
    induction m with
    | zero => exact u
    | succ m ih => exact step _ _ ih
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (grow _))

theorem mono (d r) {s t} (u : s ≤ t) : clock d r s ≤ clock d r t := by
  induction r generalizing s t with
  | zero => exact Nat.succ_le_succ u
  | succ r ih =>
    rw [clock]
    exact loop (fun a b p => ih (Nat.succ_le_succ p))
      (fun a => Nat.lt_trans (Nat.lt_succ_self _) (past _ _ _)) u
      (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide) u) _)))

theorem exactTime (d r t) : Peak (read d r t) (clock d r t) := by
  induction r generalizing t with
  | zero => simp [Peak,clock,read]
  | succ r ih =>
    let f := fun i => clock d r (i+1)
    let p := fun i j => read d r (i+1) j
    have real (k i) : Rewrite.Path p k i (repeatOp f k i) := by
      induction k generalizing i with
      | zero => exact .stay
      | succ k it => rw [turn];exact .via (ih (i+1)).1 (it _)
    have cost {k i j} (e : Rewrite.Path p k i j) : j ≤ repeatOp f k i := by
      induction e with
      | stay => exact Nat.le_refl _
      | @via k a b c u _ it =>
        rw [turn]
        exact Nat.le_trans it (loop (f:=f) (g:=f)
          (fun _ _ h => mono _ _ (Nat.succ_le_succ h))
          (fun _ => Nat.lt_trans (Nat.lt_succ_self _) (past _ _ _))
          ((ih (a+1)).2 b u) (Nat.le_refl k))
    rw [clock]
    constructor
    · rw [read]
      refine ⟨_,_,long d t,final t _,?_⟩
      rw [(counted d _).1]
      exact real _ _
    intro j e
    rw [read] at e
    obtain ⟨l,a,h,_,path⟩ := e
    exact Nat.le_trans (cost path) (loop (f:=f) (g:=f)
      (fun _ _ v => mono _ _ (Nat.succ_le_succ v))
      (fun _ => Nat.lt_trans (Nat.lt_succ_self _) (past _ _ _))
      (Nat.le_refl _) (Nat.succ_le_succ (lengthBound h)))

theorem sharp (n) : last n = clock n n n := by
  have q := exactTime n n n
  have e : Peak (read n n n) (last n) := hasPeak q.2 ⟨_,q.1⟩
  exact Nat.le_antisymm (q.2 _ e.1) (e.2 _ q.1)

theorem ample {d} (p : 0 < d) (r t) : finish r t ≤ clock d r t := by
  induction r generalizing t with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [finish,clock]
    apply loop _ _ (Nat.le_refl _)
    · exact Nat.succ_le_succ (Nat.le_trans (by have := Nat.lt_two_pow_self (n:=t);omega :
        t ≤ 2^t-1) (Nat.le_mul_of_pos_left _ p))
    · exact fun a b h => Nat.le_trans (ih a) (mono _ _ (Nat.le_succ_of_le h))
    exact fun _ => Nat.lt_trans (Nat.lt_succ_self _) (past _ _ _)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < last n := by
  rw [sharp]
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (Nat.lt_of_lt_of_le (Reactor.payoff h) (ample (by omega) _ _))

end Reset

theorem fiftySecondLarge : 256 ≤ fiftySecondEntry :=
  Nat.le_trans fiftyFirstLarge (Nat.le_of_lt fiftySecondWins)

namespace PlotScale
theorem fiftyThirdJump : unit fiftySecondEntry < fiftyThirdEntry :=
  Reset.lower (Nat.le_trans (by decide) fiftySecondLarge)
end PlotScale

theorem fiftyThirdWins : fiftySecondEntry < fiftyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fiftySecondLarge)) PlotScale.fiftyThirdJump

end
end TreeColors

/- ColorChorus.lean -/
namespace TreeColors
noncomputable section
namespace Chorus

abbrev Score := Nat → Nat → Nat → Nat → Prop
def fits (d w : Nat) (x : Rate) := ∀ i, i < d → x i < w
def beat (T : Score) (d w cut : Nat) (x y : Rate) :=
  fits d w x ∧ fits d w y ∧
  ∃ s, s < d ∧ ∀ i, i < d → i ≠ cut → T i s (x i) (y i)
def infinite (T : Score) (d w cut) :=
  ∃ z : Nat → Rate, ∀ t, beat T d w cut (z t) (z (t+1))
def conflict (T : Score) (d w) :=
  ¬infinite T d w d ∧ ∀ i, i < d → infinite T d w i
def lasts (T : Score) (d w k) :=
  ∃ z : Nat → Rate, ∀ t, t < k → beat T d w d (z t) (z (t+1))
def limit (n) := minimum fun k =>
  ∀ w, Machine.Output n w → ∀ T, conflict T n w → ¬lasts T n w k

end Chorus

def fiftyFourthEntry := Chorus.limit fiftyThirdEntry

namespace Chorus

variable {T : Score} {d w k : Nat}
theorem cycle {z : Nat → Rate} (h : ∀ t, t < k → beat T d w d (z t) (z (t+1)))
    {a b} (p : a < b) (q : b ≤ k) (e : Agree d (z a) (z b)) :
    infinite T d w d := by
  refine ⟨fun t => z (a+t%(b-a)),?_⟩
  intro t
  have l := Nat.mod_lt t (show 0 < b-a by omega)
  have g := h (a+t%(b-a)) (by omega)
  change beat T d w d (z _) (z (a+(t+1)%(b-a)))
  rw [← Nat.mod_add_mod t (b-a) 1]
  by_cases lt : t%(b-a)+1 < b-a
  · rw [Nat.mod_eq_of_lt lt,← Nat.add_assoc]
    exact g
  rw [show t%(b-a)+1=b-a by omega,Nat.mod_self,Nat.add_zero]
  rw [show a+t%(b-a)+1=b by omega] at g
  obtain ⟨u,v,s,c,f⟩ := g
  exact ⟨u,fun i hi => (e _ hi).symm ▸ v i hi,s,c,
    fun i hi y => (e _ hi).symm ▸ f i hi y⟩

theorem short (stop : ¬infinite T d w d) (h : lasts T d w k) (p : 0 < k) : k < w^d := by
  obtain ⟨z,v⟩ := h
  let row := fun i => (List.range d).map (z i)
  have diff : ((List.range (k+1)).map row).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro a b _ r lt eq
    exact stop (cycle v lt (Nat.le_of_lt_succ (List.mem_range.mp r))
      (fun i hi => List.map_inj_left.mp eq _ (List.mem_range.mpr hi)))
  have ub : ((List.range (k+1)).map row).length ≤
      (Partite.options (List.range w) d).length := by
    apply diff.length_le_of_subset
    intro r t
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp t
    have l := List.mem_range.mp m
    have u : fits d w (z i) := by
      by_cases e : i < k
      · exact (v i e).1
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact (v a (by omega)).2.1
    let f := fun j => if j < d then z i j else z i 0
    by_cases a : 0 < d
    · have b (j) : f j ∈ List.range w := by
        apply List.mem_range.mpr
        unfold f
        split
        · exact u _ (by assumption)
        exact u _ a
      rw [show row i = (List.range d).map f by
        exact List.map_inj_left.mpr fun j r => (ite_eq_left (List.mem_range.mp r)).symm]
      simpa using Partite.pack f b (List.range d)
    simp [row,Nat.eq_zero_of_not_pos a,Partite.options]
  simp [Partite.total] at ub
  exact ub

end Chorus

end
end TreeColors

/- ColorBaton.lean -/
namespace TreeColors
noncomputable section
namespace Chorus

def baton (w : Nat) : Score := fun i s x y =>
  if i < s then x+1 = w ∧ y = 0 else if i = s then y = x+1 else y = x

def tail (x : Rate) : Rate := fun i => x (i+1)
def put (x : Nat) (u : Rate) : Rate
  | 0 => x
  | i+1 => u i

def value (w : Nat) : Nat → Rate → Nat
  | 0,_ => 0
  | d+1,x => x 0 + w * value w d (tail x)

variable {w d : Nat} {x y : Rate}

theorem fitTail (h : fits (d+1) w x) : fits d w (tail x) :=
  fun i l => h (i+1) (Nat.succ_lt_succ l)

theorem fitPut {u : Nat} (a : u < w) (h : fits d w x) : fits (d+1) w (put u x) := by
  rintro (_|i) p
  · exact a
  exact h _ (Nat.lt_of_succ_lt_succ p)

theorem bound (h : fits d w x) : value w d x < w^d := by
  induction d generalizing x with
  | zero => simp [value]
  | succ d ih =>
    have b := Nat.mul_le_mul_left w (show value w d (tail x)+1 ≤ w^d from ih (fitTail h))
    have a := h 0 (Nat.succ_pos _)
    rw [value,Nat.pow_succ']
    rw [Nat.mul_succ] at b
    omega

theorem same (h : Agree d x y) : value w d x = value w d y := by
  induction d generalizing x y with
  | zero => rfl
  | succ d ih =>
    rw [value,value,h 0 (Nat.succ_pos _),ih (x:=tail x) (y:=tail y)
      (fun i p => h (i+1) (Nat.succ_lt_succ p))]

theorem addOne (e : beat (baton w) d w d x y) : value w d y = value w d x + 1 := by
  induction d generalizing x y with
  | zero => obtain ⟨_,_,s,h,_⟩ := e;omega
  | succ d ih =>
    obtain ⟨u,v,s,h,t⟩ := e
    have b := t 0 (Nat.succ_pos _) (by omega)
    rw [value,value]
    cases s with
    | zero =>
      simp [baton] at b
      have r : Agree d (tail y) (tail x) := by
        intro i l
        simpa [baton,tail] using t (i+1) (by omega) (by omega)
      rw [same r,b];omega
    | succ s =>
      simp [baton] at b
      have g : beat (baton w) d w d (tail x) (tail y) := by
        refine ⟨fitTail u,fitTail v,s,by omega,?_⟩
        intro i l _
        simpa [baton,tail] using t (i+1) (by omega) (by omega)
      rw [ih g,Nat.mul_succ];omega

theorem next (a : fits d w x) (p : value w d x+1 < w^d) :
    ∃ y, beat (baton w) d w d x y := by
  induction d generalizing x with
  | zero => simp [value] at p
  | succ d ih =>
    by_cases b : x 0+1 < w
    · refine ⟨_,a,fitPut b (fitTail a),0,Nat.succ_pos _,?_⟩
      rintro (_|i) _ _
      · simp [baton,put]
      simp [baton,put,tail]
    have z := a 0 (Nat.succ_pos _)
    have l : value w d (tail x)+1 < w^d := by
      apply Nat.lt_of_not_ge
      intro r
      have h := Nat.mul_le_mul_left w r
      rw [value,Nat.pow_succ'] at p
      rw [Nat.mul_succ] at h
      omega
    obtain ⟨v,_,u,s,c,t⟩ := ih (fitTail a) l
    refine ⟨_,a,fitPut (show 0 < w by omega) u,s+1,by omega,?_⟩
    rintro (_|i) e _
    · simp [baton,put];omega
    simpa [baton,put,tail] using t i (by omega) (by omega)

theorem minimal (p : 0 < w) : conflict (baton w) d w := by
  constructor
  · rintro ⟨z,h⟩
    have grow (k) : k ≤ value w d (z k) := by
      induction k with
      | zero => omega
      | succ k ih => rw [addOne (h k)];omega
    exact Nat.not_lt_of_ge (grow _) (bound (h (w^d)).1)
  intro i l
  let Good := {x : Rate // fits d w x}
  have live (x : Good) : ∃ y : Good, beat (baton w) d w i x.val y.val := by
    let Q := fun j => j = i ∨ x.val j + 1 < w
    obtain ⟨s,u,r⟩ := naturalsLeast Q ⟨i,Or.inl rfl⟩
    have v := r i (Or.inl rfl)
    let y := fun j => if j < s then 0 else if j = s ∧ j ≠ i then x.val j+1 else x.val j
    have b : fits d w y := by
      intro j h
      unfold y
      split
      · exact p
      split
      · unfold Q at u;grind
      exact x.property _ h
    refine ⟨⟨y,b⟩,x.property,b,s,by omega,?_⟩
    intro j h a
    change baton w j s (x.val j) (y j)
    by_cases t : j < s
    · have g := x.property j h
      have u' : ¬ Q j := fun c => Nat.not_le_of_gt t (r j c)
      simp [baton,y,t]
      exact Nat.le_antisymm g (Nat.le_of_not_gt (fun e => u' (Or.inr e)))
    simp [baton,y,t,a]
  let f := fun x => Classical.choose (live x)
  let a : Good := ⟨fun _ => 0,fun _ _ => p⟩
  exact ⟨fun k => (repeatOp f k a).val,fun k => Classical.choose_spec (live _)⟩

theorem play (k : Nat) (h : fits d w x) (g : value w d x + k < w^d) :
    ∃ z : Nat → Rate, z 0 = x ∧ ∀ t, t < k → beat (baton w) d w d (z t) (z (t+1)) := by
  induction k generalizing x with
  | zero => exact ⟨fun _ => x,rfl,fun _ p => False.elim (Nat.not_lt_zero _ p)⟩
  | succ k ih =>
    obtain ⟨y,b⟩ := next h (by omega)
    obtain ⟨z,e,v⟩ := ih b.2.1 (by rw [addOne b];omega)
    refine ⟨fun t => match t with | 0 => x | j+1 => z j,rfl,?_⟩
    rintro (_|t) l
    · exact show beat (baton w) d w d x (z 0) from e.symm ▸ b
    exact v _ (by omega)

theorem possible (p : 0 < w) {k} (h : k < w^d) : lasts (baton w) d w k := by
  have u (r) : value w r (fun _ => 0) = 0 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [value,show tail (fun _ => 0) = (fun _ => 0) by rfl,ih,Nat.mul_zero]
  obtain ⟨z,_,v⟩ := play k (x:=fun _ => 0) (w:=w) (d:=d) (fun _ _ => p) (by rw [u];omega)
  exact ⟨z,v⟩

theorem sharp {n} (h : 64 ≤ n) : limit n = Machine.best n ^ n := by
  have a := Machine.bestSpec (by omega : 2 ≤ n)
  have b := Machine.lower h
  have p : 0 < Machine.best n := Nat.lt_of_le_of_lt (Nat.zero_le _) b
  have q : 0 < Machine.best n ^ n := Nat.pow_pos p
  unfold limit
  have endAt (w) (e : Machine.Output n w) (T) (l : conflict T n w) :
      ¬lasts T n w (Machine.best n ^ n) :=
    fun s => Nat.not_lt_of_ge (Nat.pow_le_pow_left (a.2 w e) n) (short l.1 s q)
  obtain ⟨z,t⟩ := minimumSpec (P:=fun k =>
    ∀ w, Machine.Output n w → ∀ T, conflict T n w → ¬lasts T n w k) ⟨_,endAt⟩
  exact Nat.le_antisymm (t _ endAt) (Nat.le_of_not_gt (fun r =>
    z _ a.1 _ (minimal p) (possible p r)))

theorem lower {n} (h : 64 ≤ n) :
    repeatOp PlotScale.unit (PlotScale.unit n) n < limit n := by
  rw [sharp h]
  have m := Machine.lower h
  have p : 0 < Machine.best n := Nat.lt_of_le_of_lt (Nat.zero_le _) m
  exact Nat.lt_of_lt_of_le m (by simpa using Nat.pow_le_pow_right p (by omega : 1 ≤ n))

end Chorus

theorem fiftyThirdLarge : 256 ≤ fiftyThirdEntry :=
  Nat.le_trans fiftySecondLarge (Nat.le_of_lt fiftyThirdWins)

namespace PlotScale
theorem fiftyFourthJump : repeatOp unit (unit fiftyThirdEntry) fiftyThirdEntry < fiftyFourthEntry :=
  Chorus.lower (Nat.le_trans (by decide) fiftyThirdLarge)
end PlotScale

theorem fiftyFourthWins : fiftyThirdEntry < fiftyFourthEntry := by
  have h : 4 ≤ fiftyThirdEntry := Nat.le_trans (by decide) fiftyThirdLarge
  exact Nat.lt_trans (PlotScale.steps h (Nat.lt_trans (by omega) (PlotScale.rise h)))
    PlotScale.fiftyFourthJump

end
end TreeColors

/- ColorRevision.lean -/
namespace TreeColors
noncomputable section
namespace Revision
open Query Machine Scan

abbrev Policy := Tape → Nat → Bool
def causal (p : Policy) := ∀ x y t, Agree t x y → p x t = p y t
def flips (g : Tape) : Nat → Nat
  | 0 => 0
  | t+1 => flips g t + if g t = g (t+1) then 0 else 1
def bit (s : Nat) := decide (s%2 = 1)

def runs (n : Nat) (b : Box) (x : Tape) (s : Rate) :=
  Eval b.p b.e n 0 0 (s 0) ∧ ∀ t, Scan.read b x t (s t) (s (t+1))
def learns (n : Nat) (b : Box) (p : Policy) :=
  causal p ∧ ∀ x, ∃ s, runs n b x s ∧ ∃ i, ∀ t, i ≤ t → p x t = bit (s t)
def enough (n : Nat) (b : Box) (k : Nat) :=
  ∃ p, learns n b p ∧ ∀ x t, flips (p x) t ≤ k
def score (n : Nat) (b : Box) (k : Nat) :=
  Size n b ∧ enough n b k ∧ ∀ j, enough n b j → k ≤ j
def worst (n) := peak (fun k => ∃ b, score n b k)

end Revision

def fiftyFifthEntry := Revision.worst fiftyFourthEntry

namespace Revision
open Query Machine Scan

theorem determinate {n b x s u} (a : runs n b x s) (v : runs n b x u) : s = u := by
  funext t
  induction t with
  | zero => exact unique a.1 v.1
  | succ t ih =>
    have q := a.2 t
    rw [ih] at q
    exact unique q (v.2 t)

theorem increasing (g : Tape) {u v} (h : u ≤ v) : flips g u ≤ flips g v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [flips];omega

theorem charge (g : Tape) {u v} (h : u ≤ v) (r : g u ≠ g v) : flips g u < flips g v := by
  induction h with
  | refl => contradiction
  | @step v l ih =>
    rw [flips]
    split
    · rename_i e
      exact ih (by rwa [e])
    exact Nat.succ_le_succ (increasing g l)

theorem settles (p : Policy) {k} (a : ∀ x t, flips (p x) t ≤ k) (x) :
    ∃ i, ∀ t, i ≤ t → p x t = p x i := by
  have q := hasPeak (P:=fun i => ∃ t, flips (p x) t = i)
    (b:=k) (by rintro i ⟨t,rfl⟩;exact a x t) ⟨_,0,rfl⟩
  obtain ⟨⟨u,e⟩,h⟩ := q
  refine ⟨u,fun t l => ?_⟩
  apply Classical.byContradiction
  intro ne
  have r := charge (p x) l (Ne.symm ne)
  rw [e] at r
  exact Nat.not_lt_of_ge (h _ ⟨t,rfl⟩) r

theorem ceiling (n : Nat) : ∃ m, ∀ k, (∃ b, score n b k) → k ≤ m := by
  let l := pool n
  let boxes := l.flatMap (fun p => l.flatMap (fun e =>
    l.flatMap (fun q => l.map (Box.mk p e q))))
  obtain ⟨m,q⟩ := boundOn boxes (score n)
    (fun _ _ _ p r => Nat.le_antisymm (p.2.2 _ r.2.1) (r.2.2 _ p.2.1))
  refine ⟨m,?_⟩
  rintro k ⟨b,p⟩
  obtain ⟨u,v⟩ := p.1
  apply q b _ k p
  exact List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩

end Revision

end
end TreeColors

/- ColorWaiting.lean -/
namespace TreeColors
noncomputable section
namespace Revision
open Query Machine Scan

def left (k : Nat) (x : Tape) : Rate
  | 0 => k
  | t+1 => left k x t - (x (t+1)).toNat
def track (k : Nat) (x : Tape) (t : Nat) := left k x (t-1)
def mimic (k : Nat) : Policy := fun x t => bit (track k x t)

theorem atStep (k) (x) {t} (p : 0 < t) :
    track k x (t+1) = track k x t - (x t).toNat := by
  cases t with
  | zero => omega
  | succ t => rfl

theorem prefixOK (k) {x y t} (h : Agree t x y) : track k x t = track k y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases a : t = 0
    · subst t;rfl
    rw [atStep k x (by omega),atStep k y (by omega),h t (by omega),
      ih (fun i p => h i (by omega))]

theorem economical (k) (x t) : flips (mimic k x) t + track k x t ≤ k := by
  induction t with
  | zero => simp [flips,track,left]
  | succ t ih =>
    rw [flips]
    by_cases g : 0 < t
    · have s := atStep k x g
      split
      · omega
      rename_i e
      have v : track k x (t+1) ≠ track k x t :=
        fun v => e (congrArg bit v.symm)
      omega
    rw [Nat.eq_zero_of_not_pos g]
    simp [flips,mimic,track,left]

def right (k : Nat) (p : Policy) :=
  ∀ x, ∃ i, ∀ t, i ≤ t → p x t = bit (track k x t)
def quiet (x : Tape) (i : Nat) := ∀ t, i ≤ t → x t = false

theorem holds (k) {x i} (a : 0 < i) (z : quiet x i) {t} (h : i ≤ t) :
    track k x t = track k x i := by
  induction h with
  | refl => rfl
  | @step t u ih =>
    rw [atStep k x (t:=t) (Nat.lt_of_lt_of_le a u),z _ u,ih]
    rfl

theorem matching {p : Policy} (c : causal p) {x y : Tape} {i} (h : Agree i x y) :
    flips (p x) i = flips (p y) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have l : Agree i x y := fun j e => h j (by omega)
    rw [flips,flips,ih l,c _ _ _ l,c _ _ _ h]

theorem toggle (r) : bit (r+1) ≠ bit r := by simp [bit];omega

theorem force {p : Policy} {k} (c : causal p) (h : right k p) (r)
    {x : Tape} {t} (a : 0 < t) (e : track k x t = r) (g : p x t = bit r) :
    ∃ y v, flips (p x) t + r ≤ flips (p y) v := by
  induction r generalizing x t with
  | zero => exact ⟨x,t,Nat.le_refl _⟩
  | succ r ih =>
    let y : Tape := fun j => if j < t then x j else decide (j = t)
    have same : Agree t x y := fun j l => (ite_eq_left l).symm
    have z : quiet y (t+1) := by
      intro j b
      simp [y,show ¬j<t by omega,show j ≠ t by omega]
    have q : track k y (t+1) = r := by
      rw [atStep _ _ a,← prefixOK k same,e,show y t = true by simp [y]]
      rfl
    obtain ⟨i,u⟩ := h y
    let s := t+1+i
    have b : track k y s = r := (holds k (by omega) z (by unfold s;omega)).trans q
    have j : p y s = bit r := (u s (by unfold s;omega)).trans (congrArg bit b)
    have v : p y t ≠ p y s := by rw [← c _ _ _ same,g,j];exact toggle _
    have m := charge (p y) (show t ≤ s by unfold s;omega) v
    obtain ⟨w,l,f⟩ := ih (by unfold s;omega) b j
    exact ⟨w,l,by rw [matching c same];omega⟩

theorem necessary {p : Policy} {k} (c : causal p) (h : right k p) : ∃ y v, k ≤ flips (p y) v := by
  obtain ⟨i,u⟩ := h Blank
  have q : track k Blank (i+1) = k := holds k (i:=1) (by decide) (fun _ _ => rfl) (by omega)
  obtain ⟨y,v,b⟩ := force c h k (by omega) q ((u _ (by omega)).trans (congrArg bit q))
  exact ⟨y,v,by omega⟩

end Revision

end
end TreeColors

/- ColorRevisionsBound.lean -/
namespace TreeColors
noncomputable section
namespace Revision
open Query Machine Scan Expr PlotScale

def rule := test z (call x zero x) (test y x (dec x))
def counter (p e : Expr) : Box := ⟨p,e,routine,rule⟩
def amount (m : Nat) := repeatOp unit m m
def state (m : Nat) (v : Tape) : Rate
  | 0 => m
  | t+1 => left (amount m) v t

theorem realize {p e n m} (h : 4 ≤ m) (a : Eval p e n 0 0 m) (v : Tape) :
    runs n (counter p e) v (state m v) := by
  refine ⟨a,?_⟩
  rintro (_|t)
  · exact .yes .vz (.run .vx .lit .vx (outerRun h _))
  change Eval routine rule _ (v (t+1)).toNat _ (left (amount m) v (t+1))
  rw [left]
  cases v (t+1) with
  | false => exact .no .vz (.yes .vy .vx)
  | true => exact .no .vz (.no .vy (.down .vx))

theorem optimal {p e n m} (u : Size n (counter p e)) (h : 4 ≤ m) (a : Eval p e n 0 0 m) :
    score n (counter p e) (amount m) := by
  refine ⟨u,⟨mimic _,⟨fun _ _ _ l => congrArg bit (prefixOK _ l),?_⟩,
    fun v t => Nat.le_trans (Nat.le_add_right _ _) (economical _ v t)⟩,?_⟩
  · intro v
    refine ⟨_,realize h a v,1,?_⟩
    rintro (_|t) l
    · omega
    rfl
  rintro j ⟨f,⟨c,z⟩,b⟩
  have v : right (amount m) f := by
    intro w
    obtain ⟨s,r,i,g⟩ := z w
    obtain rfl := determinate r (realize h a w)
    refine ⟨i+1,?_⟩
    rintro (_|t) l
    · omega
    exact g _ (by omega)
  obtain ⟨w,t,o⟩ := necessary c v
  exact Nat.le_trans o (b w t)

theorem lower {n} (h : 64 ≤ n) : repeatOp unit (Machine.best n) n < worst n := by
  obtain ⟨p,e,l,b⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have r := optimal (p:=p) (e:=e) (n:=n)
    ⟨l,Nat.le_trans (by decide +kernel : cost routine + cost rule ≤ 64) h⟩ (by omega) b
  obtain ⟨m,u⟩ := ceiling n
  have q : Peak (fun k => ∃ a, score n a k) (worst n) := hasPeak u ⟨_,_,r⟩
  have z := Intervals.exponential (by omega : 4 ≤ n) g (Machine.best n-1)
  rw [show Machine.best n-1+1 = Machine.best n by omega] at z
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.lt_two_pow_self z) (q.2 _ ⟨_,r⟩)

end Revision

theorem fiftyFourthLarge : 256 ≤ fiftyFourthEntry :=
  Nat.le_trans fiftyThirdLarge (Nat.le_of_lt fiftyFourthWins)

namespace PlotScale
theorem fiftyFifthJump :
    repeatOp unit (Machine.best fiftyFourthEntry) fiftyFourthEntry < fiftyFifthEntry :=
  Revision.lower (Nat.le_trans (by decide) fiftyFourthLarge)
end PlotScale

theorem fiftyFifthWins : fiftyFourthEntry < fiftyFifthEntry := by
  have h := fiftyFourthLarge
  have b : fiftyFourthEntry < Machine.best fiftyFourthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fiftyFourthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fiftyFourthEntry))
    PlotScale.fiftyFifthJump

end
end TreeColors

/- ColorRegister.lean -/
namespace TreeColors
noncomputable section
namespace Register

def atSlot (z b i : Nat) := z % (b*(i+1)+1)
structure Row where
  level : Nat
  start : Nat
  times : Nat
  out : Nat

abbrev Table := Nat → Row
def decode (z b : Nat) : Table := fun i =>
  ⟨atSlot z b (4*i),atSlot z b (4*i+1),
   atSlot z b (4*i+2),atSlot z b (4*i+3)⟩

def legal (T : Table) (i : Nat) : Row → Prop
  | ⟨_,s,0,u⟩ => s ≤ u
  | ⟨0,s,k+1,u⟩ => ∃ j < i, ∃ v, T j = ⟨0,s,k,v⟩ ∧ v+v ≤ u
  | ⟨d+1,s,k+1,u⟩ => ∃ j < i, ∃ l < i, ∃ v w,
      T j = ⟨d+1,s,k,v⟩ ∧ T l = ⟨d,v,v+1,w⟩ ∧ w ≤ u
def sound (T : Table) (m : Nat) := ∀ i, i < m → legal T i (T i)
def certifies (n z : Nat) := ∃ b ≤ z, ∃ i ≤ z,
  sound (decode z b) (i+1) ∧ ∃ u, decode z b i = ⟨n,n,1,u⟩
def bits (n) := minimum (fun k => ∃ z, z < 2^k ∧ certifies n z)

end Register

def fiftySixthEntry := Register.bits fiftyFifthEntry

namespace Register
open Ratio

theorem translate {a m : Nat} (cp : Nat.Coprime a m) (p : 0 < m) (x y : Nat) :
    ∃ t, (x+a*t)%m = y%m := by
  let f := fun i => (x+a*i)%m
  have inj : ((List.range m).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ v l e
    have r : x+a*j = x+a*i+a*(j-i) := by
      rw [Nat.mul_sub];have := Nat.mul_le_mul_left a (Nat.le_of_lt l);omega
    change (x+a*i)%m = (x+a*j)%m at e
    rw [r] at e
    have q : m ∣ a*(j-i) := by
      obtain ⟨u,v,h⟩ := Nat.mod_eq_mod_iff.mp e
      have w : a*(j-i) = u*m-v*m := by omega
      rw [w]
      exact Nat.dvd_sub (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
    have g := Nat.le_of_dvd (show 0 < j-i by omega) (cp.symm.dvd_of_dvd_mul_left q)
    have := List.mem_range.mp v
    omega
  apply Classical.byContradiction
  intro h
  have dis : y%m ∉ (List.range m).map f := by
    intro v
    obtain ⟨t,_,e⟩ := List.mem_map.mp v
    exact h ⟨t,e⟩
  have e := List.nodup_cons.mpr ⟨dis,inj⟩
  have u : (y%m :: (List.range m).map f).length ≤ (List.range m).length := by
    apply e.length_le_of_subset
    intro v t
    rcases List.mem_cons.mp t with rfl|s
    · exact List.mem_range.mpr (Nat.mod_lt _ p)
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp s
    exact List.mem_range.mpr (Nat.mod_lt _ p)
  simp at u;omega

theorem chinese {N k : Nat} (l : k ≤ slots N) (f : Rate) (u : ∀ i, i < k → f i < reg N i) :
    ∃ x a, 0 < a ∧ (∀ i, i < k → x % reg N i = f i ∧ reg N i ∣ a) ∧
      ∀ j, k ≤ j → j < slots N → Nat.Coprime a (reg N j) := by
  induction k with
  | zero => exact ⟨0,1,by decide,by simp,fun _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨x,a,p,h,v⟩ := ih (by omega) (fun i t => u i (by omega))
    have g := big N k
    obtain ⟨t,e⟩ := translate (v k (Nat.le_refl _) l) (by omega) x (f k)
    rw [Nat.mod_eq_of_lt (u k (by omega))] at e
    refine ⟨x+a*t,a*reg N k,Nat.mul_pos p (by omega),?_,?_⟩
    · intro i r
      by_cases b : i=k
      · subst i;exact ⟨e,Nat.dvd_mul_left ..⟩
      obtain ⟨s,q⟩ := h i (by omega)
      refine ⟨?_,Nat.dvd_trans q (Nat.dvd_mul_right ..)⟩
      rw [← s]
      obtain ⟨d,w⟩ := Nat.dvd_trans q (Nat.dvd_mul_right a t)
      rw [w,Nat.add_mul_mod_self_left]
    exact fun j r w => (v j (by omega) w).mul_left (relativelyPrime (by omega) w)

theorem encode (f : Rate) (k : Nat) :
    ∃ z b, k ≤ z ∧ b ≤ z ∧ ∀ i, i < k → atSlot z b i = f i := by
  obtain ⟨m,v⟩ := Machine.boundOn (List.range k) (fun i j => j = f i)
    (fun _ _ _ a b => a.trans b.symm)
  let N := k+m
  let b := fact (slots N)
  have l : k ≤ slots N := by unfold slots N;omega
  have p : 0 < slots N := by unfold slots;omega
  have q : slots N ≤ b := Nat.le_of_dvd (factPos _) (divides p (Nat.le_refl _))
  have u (i) (r : i < k) : f i < reg N i := by
    have a := v i (List.mem_range.mpr r) _ rfl
    have s : m ≤ b := Nat.le_trans (show m ≤ slots N by unfold slots N;omega) q
    exact Nat.lt_succ_of_le (Nat.le_trans a (Nat.le_trans s (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  obtain ⟨x,a,r,h,_⟩ := chinese l f u
  have w : b ≤ x+a*b := Nat.le_trans (Nat.le_mul_of_pos_left _ r) (Nat.le_add_left ..)
  refine ⟨_,b,Nat.le_trans l (Nat.le_trans q w),w,?_⟩
  intro i s
  change (x+a*b)%reg N i = f i
  obtain ⟨g,d⟩ := h i s
  obtain ⟨t,o⟩ := Nat.dvd_trans d (Nat.dvd_mul_right a b)
  rw [o,Nat.add_mul_mod_self_left,g]

def flatten (T : Table) (i : Nat) :=
  let r := T (i/4)
  if i%4 = 0 then r.level else if i%4 = 1 then r.start else if i%4 = 2 then r.times else r.out

theorem capture (T : Table) (m : Nat) :
    ∃ z b, m ≤ z ∧ b ≤ z ∧ Agree m (decode z b) T := by
  obtain ⟨z,b,p,q,u⟩ := encode (flatten T) (4*m)
  refine ⟨z,b,by omega,q,?_⟩
  intro i h
  rw [decode,u _ (by omega),u _ (by omega),u _ (by omega),u _ (by omega)]
  simp [flatten,show (4*i+1)/4=i by omega,show (4*i+2)/4=i by omega,
    show (4*i+3)/4=i by omega,show (4*i+1)%4=1 by omega,show (4*i+2)%4=2 by omega,
    show (4*i+3)%4=3 by omega]

end Register

end
end TreeColors

/- ColorLedger.lean -/
namespace TreeColors
noncomputable section
namespace Register

variable {T U : Table} {i m : Nat} {r : Row}

theorem localRule (h : Agree i T U) (a : legal T i r) : legal U i r := by
  obtain ⟨d,s,k,u⟩ := r
  cases k with
  | zero => exact a
  | succ k =>
    cases d with
    | zero =>
      obtain ⟨j,v,w,l,g⟩ := a
      exact ⟨j,v,w,(h j v).symm.trans l,g⟩
    | succ d =>
      obtain ⟨j,v,y,p,q,b,c,e,f⟩ := a
      exact ⟨j,v,y,p,q,b,(h j v).symm.trans c,(h y p).symm.trans e,f⟩

theorem copy (h : Agree m T U) (a : sound T m) : sound U m := by
  intro i l
  rw [← h i l]
  exact localRule (fun j v => h j (by omega)) (a i l)

theorem append (a : sound T m) (p : legal T m r) :
    ∃ U, sound U (m+1) ∧ Agree m T U ∧ U m = r := by
  let f := fun i => if i=m then r else T i
  have e : Agree m T f := fun i l => (ite_eq_right (Nat.ne_of_lt l)).symm
  have g : f m = r := ite_eq_left rfl
  refine ⟨f,?_,e,g⟩
  intro i l
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with b|b
  · exact copy e a i b
  subst i
  rw [g]
  exact localRule e p

theorem build (d s k) (a : sound T m) :
    ∃ U j u, m ≤ j ∧ sound U (j+1) ∧ Agree m T U ∧ U j = ⟨d,s,k,u⟩ := by
  have base (d s) {T : Table} {m} (p : sound T m) :
      ∃ U j u, m ≤ j ∧ sound U (j+1) ∧ Agree m T U ∧ U j = ⟨d,s,0,u⟩ := by
    obtain ⟨U,v,w,z⟩ := append (r:=⟨d,s,0,s⟩) p (Nat.le_refl _)
    exact ⟨U,m,s,Nat.le_refl _,v,w,z⟩
  induction d generalizing s k m T with
  | zero =>
    induction k generalizing m T with
    | zero => exact base _ _ a
    | succ k ih =>
      obtain ⟨U,j,u,r,h,b,e⟩ := ih a
      have y : legal U (j+1) ⟨0,s,k+1,u+u⟩ := ⟨j,by omega,u,e,Nat.le_refl _⟩
      obtain ⟨V,l,c,z⟩ := append h y
      exact ⟨V,j+1,_,by omega,l,fun i w => (b i w).trans (c _ (by omega)),z⟩
  | succ d ih =>
    induction k generalizing m T with
    | zero => exact base _ _ a
    | succ k loop =>
      obtain ⟨U,j,u,r,h,b,e⟩ := loop a
      obtain ⟨V,l,v,p,q,f,t⟩ := ih u (u+1) h
      have y : legal V (l+1) ⟨d+1,s,k+1,v⟩ :=
        ⟨j,by omega,l,by omega,u,v,(f j (by omega)).symm.trans e,t,Nat.le_refl _⟩
      obtain ⟨W,c,g,z⟩ := append q y
      exact ⟨W,l+1,_,by omega,c,
        fun i w => (b i w).trans ((f _ (by omega)).trans (g _ (by omega))),z⟩

theorem existsCode (n) : ∃ z, certifies n z := by
  let T : Table := fun _ => ⟨0,0,0,0⟩
  obtain ⟨U,j,u,_,h,_,e⟩ := build n n 1 (T:=T) (m:=0) (fun i l => False.elim (by omega))
  obtain ⟨z,b,v,r,w⟩ := capture U (j+1)
  exact ⟨z,b,r,j,by omega,copy (fun i p => (w i p).symm) h,u,(w _ (by omega)).trans e⟩

end Register

end
end TreeColors

/- ColorRegisterSize.lean -/
namespace TreeColors
noncomputable section
namespace Register
open Vectors

def lowerRow (r : Row) := ∀ x, 0 < x → x ≤ r.start →
  2^(repeatOp (finish r.level) r.times x - x) * r.start ≤ r.out

theorem advanced (d k x : Nat) : x ≤ repeatOp (finish d) k x :=
  Nat.le_trans (Nat.le_add_right ..) (iterGE (further d) k x)

theorem more (d x) {j k : Nat} (p : j ≤ k) :
    repeatOp (finish d) j x ≤ repeatOp (finish d) k x := by
  induction p with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (further d _))

theorem inspect {T : Table} {m} (a : sound T m) (i) (l : i < m) : lowerRow (T i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have e := a i l
    generalize g : T i = r at e ⊢
    obtain ⟨d,s,k,u⟩ := r
    intro x p q
    change x ≤ s at q
    change 2^(repeatOp (finish d) k x - x) * s ≤ u
    cases k with
    | zero =>
      rw [repeatOp,Nat.sub_self,Nat.pow_zero,Nat.one_mul]
      exact e
    | succ k =>
      let b := repeatOp (finish d) k x
      have y : x ≤ b := advanced d k x
      cases d with
      | zero =>
        obtain ⟨j,r,v,h,t⟩ := e
        have f := ih j r (by omega)
        rw [h] at f
        have h' := f x p q
        change 2^(b-x) * s ≤ v at h'
        change 2^(b+1-x) * s ≤ u
        rw [show b+1-x=b-x+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]
        omega
      | succ d =>
        obtain ⟨j,r,z,o,v,w,h,t,c⟩ := e
        have f := ih j r (by omega)
        have g' := ih z o (by omega)
        rw [h] at f
        rw [t] at g'
        have a' := f x p q
        change 2^(b-x) * s ≤ v at a'
        have hv : b ≤ v := by
          have w' := Nat.mul_le_mul_right s (Nat.lt_two_pow_self (n:=b-x))
          change (b-x+1)*s ≤ 2^(b-x) * s at w'
          have h0 : s+(b-x) ≤ (b-x+1)*s := by
            rw [Nat.succ_mul]
            have := Nat.le_mul_of_pos_right (b-x) (Nat.lt_of_lt_of_le p q)
            omega
          omega
        have f' := g' b (by omega) hv
        change 2^(repeatOp (finish d) (v+1) b - b) * v ≤ w at f'
        have z' := more d b (Nat.succ_le_succ hv)
        have z0 : b ≤ repeatOp (finish d) (b+1) b := advanced _ _ _
        change 2^(repeatOp (finish d) (b+1) b-x) * s ≤ u
        rw [show repeatOp (finish d) (b+1) b-x =
            (repeatOp (finish d) (b+1) b-b)+(b-x) by omega,Nat.pow_add,Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.sub_le_sub_right z' _)) a') (Nat.le_trans f' c)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < bits n := by
  obtain ⟨z,q⟩ := existsCode n
  have b := (minimumSpec (P:=fun k => ∃ y, y < 2^k ∧ certifies n y)
    ⟨z,z,Nat.lt_two_pow_self,q⟩).1
  obtain ⟨y,t,u,_,i,_,a,v,g⟩ := b
  have r := inspect a i (Nat.lt_succ_self _)
  rw [g] at r
  have p := r n (by omega) (Nat.le_refl _)
  change 2^(finish n n - n) * n ≤ v at p
  have w : v ≤ y := by
    rw [← show (decode y u i).out = v from congrArg Row.out g]
    exact Nat.mod_le _ _
  have j := Reactor.payoff h
  apply Nat.lt_of_not_ge
  intro no
  have b' := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_trans no (by omega : PlotScale.unit n ≤ finish n n - n))
  have e := Nat.le_mul_of_pos_right (2^(finish n n-n)) (show 0 < n by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans b' (Nat.le_trans e (Nat.le_trans p w))) t

end Register

theorem fiftyFifthLarge : 256 ≤ fiftyFifthEntry :=
  Nat.le_trans fiftyFourthLarge (Nat.le_of_lt fiftyFifthWins)

namespace PlotScale
theorem fiftySixthJump : unit fiftyFifthEntry < fiftySixthEntry :=
  Register.lower (Nat.le_trans (by decide) fiftyFifthLarge)
end PlotScale

theorem fiftySixthWins : fiftyFifthEntry < fiftySixthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fiftyFifthLarge)) PlotScale.fiftySixthJump

end
end TreeColors

/- ColorBoundary.lean -/
namespace TreeColors
noncomputable section
namespace Octahedron

abbrev Test (A : Type) := List A → Bool

variable {A B : Type}

def cone (a : A) (f : Test A) : Test A := fun l => f (a::l)
def boundary (f : Test A) : Test A
  | [] => false
  | a::l => f l ^^ boundary (cone a f) l

theorem zero (l : List A) : boundary (fun _ => false) l = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [boundary,show cone a (fun _ => false) = (fun _ => false) by rfl,ih];rfl

theorem four (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem distribute (f g : Test A) (l) :
    boundary (fun t => f t ^^ g t) l = (boundary f l ^^ boundary g l) := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [boundary,boundary,boundary,show cone a (fun t => f t ^^ g t) =
      (fun t => cone a f t ^^ cone a g t) by rfl,ih,four]

theorem twice (f : Test A) (l) : boundary (boundary f) l = false := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [boundary,show cone a (boundary f) = (fun t => f t ^^ boundary (cone a f) t) by
      funext;rw [cone,boundary],distribute,ih]
    simp

theorem transform (f : Test B) (g : A → B) (l) :
    boundary f (l.map g) = boundary (fun t => f (t.map g)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,boundary,ih,boundary];rfl

theorem face {f g : Test A} {l} (h : boundary f l ≠ boundary g l) :
    ∃ t, t.Sublist l ∧ f t ≠ g t := by
  induction l generalizing f g with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    by_cases e : f l = g l
    · rw [boundary,boundary,e] at h
      obtain ⟨t,s,p⟩ := ih (f:=cone a f) (g:=cone a g) (fun q => h (by rw [q]))
      exact ⟨_,s.cons_cons a,p⟩
    exact ⟨_,(List.Sublist.refl _).cons a,e⟩

def symmetric (f : Test A) := ∀ {l t}, l.Perm t → f l = f t

theorem under (a : A) {f : Test A} (h : symmetric f) : symmetric (cone a f) :=
  fun e => h (List.Perm.cons a e)

theorem permute {f : Test A} (h : symmetric f) : symmetric (boundary f) := by
  intro l t e
  induction e generalizing f with
  | nil => rfl
  | cons a e ih => rw [boundary,boundary,h e,ih (under a h)]
  | swap a b l =>
    have q : cone a (cone b f) = cone b (cone a f) :=
      funext (fun t => h (List.Perm.swap _ _ _))
    rw [boundary,boundary,boundary,boundary,q]
    simp only [cone]
    generalize f (a::l) = s
    generalize f (b::l) = t
    cases s <;> cases t <;> simp
  | trans _ _ ih it => exact (ih h).trans (it h)

end Octahedron

end
end TreeColors

/- ColorSubdivision.lean -/
namespace TreeColors
noncomputable section
namespace Octahedron

variable {A B : Type}

def subdivide (F : List A → B) : Nat → Test B → Test A
  | 0,p,_ => p []
  | n+1,p,l => boundary (subdivide F n (cone (F l) p)) l

theorem linear (F : List A → B) (n) (p q : Test B) (l) :
    subdivide F n (fun t => p t ^^ q t) l = (subdivide F n p l ^^ subdivide F n q l) := by
  induction n generalizing p q l with
  | zero => rfl
  | succ n ih =>
    have u (b) : subdivide F n (cone b (fun t => p t ^^ q t)) =
        (fun r => subdivide F n (cone b p) r ^^ subdivide F n (cone b q) r) :=
      funext (ih _ _)
    rw [subdivide,u,distribute,subdivide,subdivide]

theorem null (F : List A → B) (n) : subdivide F n (fun _ => false) = (fun _ => false) := by
  funext l
  have q := linear F n (fun _ => false) (fun _ => false) l
  simpa using q

theorem chainMap (F : List A → B) (n) (p : Test B) :
    subdivide F (n+1) (boundary p) = boundary (subdivide F n p) := by
  induction n generalizing p with
  | zero =>
    funext l
    rw [subdivide]
    have q : cone (F l) (boundary p) [] = p [] := by rw [cone,boundary,boundary];simp
    rw [show subdivide F 0 (cone (F l) (boundary p)) = subdivide F 0 p from funext fun _ => q]
  | succ n ih =>
    funext l
    have q : cone (F l) (boundary p) = (fun t => p t ^^ boundary (cone (F l) p) t) :=
      funext (fun _ => by rw [cone,boundary])
    have e : subdivide F (n+1) (cone (F l) (boundary p)) =
        (fun r => subdivide F (n+1) p r ^^ boundary (subdivide F n (cone (F l) p)) r) := by
      rw [q,← ih]
      exact funext (linear _ _ _ _)
    rw [subdivide,e,distribute,twice,Bool.xor_false]

theorem equivariant {F : List A → B} {g : A → A} {j : B → B}
    (h : ∀ a l, F ((a::l).map g) = j (F (a::l))) (n) (p : Test B) (l) :
    subdivide F n p (l.map g) = subdivide F n (fun r => p (r.map j)) l := by
  induction n generalizing l p with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      rw [subdivide,subdivide,h,transform]
      congr 1
      funext t
      rw [ih]
      rfl

inductive Flag (F : List A → B) : List A → List B → Prop
  | done {l} : Flag F l []
  | more {l t v} : l ≠ [] → t.Sublist l → Flag F t v → Flag F l (F l :: v)

theorem support {F : List A → B} {n p q l}
    (h : subdivide F n p l ≠ subdivide F n q l) :
    ∃ v, Flag F l v ∧ v.length = n ∧ p v ≠ q v := by
  induction n generalizing l p q with
  | zero => exact ⟨[],.done,rfl,h⟩
  | succ n ih =>
    have z : l ≠ [] := by intro e;subst l;exact h rfl
    rw [subdivide,subdivide] at h
    obtain ⟨t,w,c⟩ := face h
    obtain ⟨v,u,r,y⟩ := ih c
    exact ⟨_,.more z w u,by simp [r],y⟩

end Octahedron

end
end TreeColors

/- ColorOrientation.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Octahedron

abbrev Atom := Nat × Bool
abbrev Side := List Atom
def flip (a : Atom) : Atom := (a.1,!a.2)
def clean (l : Side) := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b
def begins (l : Side) := ∃ a ∈ l, a.2 = true ∧ ∀ b ∈ l, a.1 ≤ b.1

theorem sign {l : Side} (e : l ≠ []) (h : clean l) :
    begins (l.map flip) ↔ ¬begins l := by
  constructor
  · rintro ⟨b,t,u,v⟩ ⟨a,w,p,q⟩
    obtain ⟨r,t',rfl⟩ := List.mem_map.mp t
    have m : r.1 ≤ a.1 := v (flip a) (List.mem_map.mpr ⟨a,w,rfl⟩)
    have eq := h r t' a w (Nat.le_antisymm m (q r t'))
    simp [eq,flip,p] at u
  intro k
  have w : ∃ i, ∃ a ∈ l, a.1 = i := by
    cases l with
    | nil => contradiction
    | cons a l => exact ⟨_,a,List.mem_cons_self,rfl⟩
  obtain ⟨i,⟨a,p,rfl⟩,q⟩ := naturalsLeast _ w
  have b : a.2 ≠ true := fun v => k ⟨a,p,v,fun r s => q _ ⟨r,s,rfl⟩⟩
  refine ⟨_,List.mem_map.mpr ⟨a,p,rfl⟩,by simp [flip,b],?_⟩
  intro r s
  obtain ⟨x,t,rfl⟩ := List.mem_map.mp s
  exact q _ ⟨x,t,rfl⟩

def index : Nat → Test Atom
  | 0,l => decide (l = [])
  | k+1,l => if begins l then boundary (index k) l else false

theorem indexSymm (k) : symmetric (index k) := by
  induction k with
  | zero =>
    intro l t p
    simp only [index,show l=[] ↔ t=[] by
      rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,p.length_eq]]
  | succ k ih =>
    intro l t p
    rw [index,index,permute ih p]
    have e : begins l ↔ begins t := by unfold begins;simp only [p.mem_iff]
    rw [propext e]

theorem doublers (k) (a l) : index k (a::a::l) = false := by
  induction k generalizing l with
  | zero => simp [index]
  | succ k ih =>
    rw [index,boundary,boundary,show cone a (cone a (index k)) = (fun _ => false) from
      funext ih,zero]
    simp [cone]

theorem distinct {l : Side} {n} (h : index n l = true) : l.Nodup := by
  suffices ∀ (t : Side), ¬t.Nodup → ∃ a s, t.Perm (a::a::s) by
    apply Classical.byContradiction
    intro a
    obtain ⟨x,s,e⟩ := this _ a
    rw [indexSymm _ e,doublers] at h
    contradiction
  intro t
  induction t with
  | nil => simp
  | cons x t ih =>
    intro e
    by_cases p : x ∈ t
    · exact ⟨x,_,List.Perm.cons _ (List.perm_cons_erase p)⟩
    obtain ⟨a,l,q⟩ := ih (fun d => e (List.nodup_cons.mpr ⟨p,d⟩))
    exact ⟨a,x::l,(List.Perm.cons x q).trans
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))⟩


theorem splitIndex (n) {l} (c : clean l)
    (e : boundary (index n) (l.map flip) = boundary (index n) l) :
    (index (n+1) l ^^ index (n+1) (l.map flip)) = boundary (index n) l := by
  by_cases t : l = []
  · subst l;rw [List.map_nil,boundary,Bool.xor_self]
  rw [index,index,e,propext (sign t c)]
  by_cases a : begins l <;> simp [a]

theorem antipodal (n) {l} (c : clean l) :
    (index (n+1) l ^^ index (n+1) (l.map flip)) = boundary (index n) l := by
  apply splitIndex _ c
  induction n generalizing l with
  | zero =>
    rw [transform]
    apply Classical.byContradiction
    intro g
    obtain ⟨t,_,q⟩ := face g
    exact q (by simp [index])
  | succ n ih =>
    have e : boundary (fun t => index (n+1) t ^^ index (n+1) (t.map flip)) l =
        boundary (boundary (index n)) l := by
      apply Classical.byContradiction
      intro g
      obtain ⟨t,p,q⟩ := face g
      have h : clean t := fun a u b v => c a (p.subset u) b (p.subset v)
      exact q (splitIndex n h (ih h))
    rw [distribute,twice] at e
    rw [transform]
    simp at e
    exact e.symm

end Octahedron

end
end TreeColors

/- ColorSphere.lean -/
namespace TreeColors
noncomputable section
namespace Octahedron

def sphere : Nat → Test Atom → Bool
  | 0,p => p []
  | d+1,p => sphere d (fun t => p ((d,true)::t) ^^ p ((d,false)::t))

theorem sumRule (d) (p q) :
    sphere d (fun t => p t ^^ q t) = (sphere d p ^^ sphere d q) := by
  induction d generalizing p q with
  | zero => rfl
  | succ d ih =>
    rw [sphere,sphere,sphere,← ih]
    congr 1
    funext t
    exact four ..

theorem none (d) : sphere d (fun _ => false) = false := by
  have h := sumRule d (fun _ => false) (fun _ => false)
  simpa using h

theorem invariant (d) (p) : sphere d (fun t => p (t.map flip)) = sphere d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [sphere,sphere,← ih (fun t => p ((d,true)::t) ^^ p ((d,false)::t))]
    congr 1
    funext t
    exact Bool.xor_comm _ _

theorem closed (d) (p) : sphere d (boundary p) = false := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    have e (t) : (boundary p ((d,true)::t) ^^ boundary p ((d,false)::t)) =
        (boundary (cone (d,true) p) t ^^ boundary (cone (d,false) p) t) := by
      rw [boundary,boundary,four,Bool.xor_self,Bool.false_xor]
    rw [sphere,funext e,sumRule,ih,ih]
    rfl

def bounded (d : Nat) (l : Side) := ∀ a ∈ l, a.1 < d
def valid (d : Nat) (l : Side) := bounded d l ∧ (l.map Prod.fst).Nodup

theorem add (d) {v l} (h : valid d l) : valid (d+1) ((d,v)::l) := by
  refine ⟨?_,?_⟩
  · intro a m
    rcases List.mem_cons.mp m with rfl|w
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (h.1 _ w)
  rw [List.map_cons,List.nodup_cons]
  refine ⟨?_,h.2⟩
  intro p
  obtain ⟨x,r,s⟩ := List.mem_map.mp p
  have t := h.1 _ r
  exact Nat.ne_of_lt t s

theorem seen {d p q} (h : sphere d p ≠ sphere d q) :
    ∃ t, valid d t ∧ p t ≠ q t := by
  induction d generalizing p q with
  | zero => exact ⟨[],by simp [valid,bounded],h⟩
  | succ d ih =>
    rw [sphere,sphere] at h
    obtain ⟨l,v,r⟩ := ih h
    by_cases e : p ((d,true)::l) = q ((d,true)::l)
    · exact ⟨_,add d (v:=false) v,fun s => r (by rw [e,s])⟩
    exact ⟨_,add d v,e⟩

variable {d m : Nat} {F : Side → Atom}

structure MapRule (F : Side → Atom) (d m : Nat) : Prop where
  odd : ∀ a l, F ((a::l).map flip) = flip (F (a::l))
  size : ∀ l, valid d l → l ≠ [] → (F l).1 < m
  keep : ∀ l, valid d l → ∀ t, t.Sublist l → t ≠ [] → (F l).1 = (F t).1 → F l = F t

theorem portion {l t} (v : valid d l) (h : t.Sublist l) : valid d t :=
  ⟨fun a p => v.1 a (h.subset p),(h.map _).nodup v.2⟩

theorem original {l v y} (h : Flag F l v) (a : y ∈ v) :
    ∃ t, t.Sublist l ∧ t ≠ [] ∧ y = F t := by
  induction h with
  | done => contradiction
  | @more l t v ne sub _ ih =>
    rcases List.mem_cons.mp a with rfl|w
    · exact ⟨_,List.Sublist.refl _,ne,rfl⟩
    obtain ⟨u,r,p,e⟩ := ih w
    exact ⟨_,r.trans sub,p,e⟩

theorem consistent (u : MapRule F d m) {l v} (h : Flag F l v) (a : valid d l) :
    clean v := by
  induction h with
  | done => simp [clean]
  | @more l t v ne sub e ih =>
    have q (x) (w : x ∈ v) (p : (F l).1 = x.1) : F l = x := by
      obtain ⟨s,b,c,rfl⟩ := original e w
      exact u.keep _ a _ (b.trans sub) c p
    intro x r y s p
    rcases List.mem_cons.mp r with rfl|r <;> rcases List.mem_cons.mp s with rfl|s
    · rfl
    · exact q _ s p
    · exact (q _ r p.symm).symm
    exact ih (portion a sub) _ r _ s p

theorem opposite (u : MapRule F d m) (n) {l} (v : valid d l) :
    (subdivide F (n+1) (index (n+1)) l ^^
      subdivide F (n+1) (index (n+1)) (l.map flip)) = boundary (subdivide F n (index n)) l := by
  rw [equivariant u.odd,← linear,← chainMap]
  apply Classical.byContradiction
  intro h
  obtain ⟨t,p,_,q⟩ := support h
  exact q (antipodal n (consistent u p v))

theorem degree (u : MapRule F d m) {j} (h : j ≤ d) :
    sphere j (subdivide F j (index j)) = true := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let P := subdivide F (j+1) (index (j+1))
    let Q := subdivide F j (index j)
    change sphere j (fun l => P ((j,true)::l) ^^ P ((j,false)::l)) = true
    rw [sumRule,← invariant j (fun l => P ((j,false)::l)),← sumRule]
    have g : sphere j (fun l => P ((j,true)::l) ^^ P ((j,false)::l.map flip)) =
        sphere j (fun l => boundary Q ((j,true)::l)) := by
      apply Classical.byContradiction
      intro e
      obtain ⟨t,v,r⟩ := seen e
      have a := add j (v:=true) v
      have b : valid d ((j,true)::t) := ⟨fun x p => Nat.lt_of_lt_of_le (a.1 x p) h,a.2⟩
      exact r (opposite u j b)
    rw [g,show (fun l => boundary Q ((j,true)::l)) =
        (fun l => Q l ^^ boundary (cone (j,true) Q) l) from funext fun _ => by rw [boundary],
        sumRule,closed,Bool.xor_false]
    exact ih (by omega)

theorem tucker (u : MapRule F d m) : d ≤ m := by
  have h := degree u (Nat.le_refl _)
  obtain ⟨l,r,p⟩ := seen (show sphere d (subdivide F d (index d)) ≠ sphere d (fun _ => false)
    by rw [h,none];decide)
  have p : subdivide F d (index d) l ≠ subdivide F d (fun _ => false) l := by rw [null];exact p
  obtain ⟨t,e,c,v⟩ := support p
  have a := distinct (show index d t = true by simpa using v)
  have q := consistent u e r
  have b : (t.map Prod.fst).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun x y ne eq => ne (q _ x _ y eq)) a)
  have w : t.map Prod.fst ⊆ List.range m := by
    intro x y
    obtain ⟨z,g,rfl⟩ := List.mem_map.mp y
    obtain ⟨s,l,n,rfl⟩ := original e g
    exact List.mem_range.mpr (u.size _ (portion r l) n)
  simpa [c] using b.length_le_of_subset w

end Octahedron

end
end TreeColors

/- ColorChannels.lean -/
namespace TreeColors
noncomputable section
namespace Channels
open Octahedron

abbrev Paint := List Nat → Nat
def batch (d k : Nat) (l : List Nat) :=
  l.Nodup ∧ k ≤ l.length ∧ ∀ x ∈ l, x < d
def apart (l r : List Nat) := ∀ x ∈ l, x ∉ r
def assigns (d k m : Nat) (C : Paint) :=
  (∀ l, batch d k l → C l < m) ∧
  ∀ l r, batch d k l → batch d k r → apart l r → C l ≠ C r
def count (d k) := minimum (fun m => ∃ C, assigns d k m C)
def price (n) := count (Suite.horizon n) (Suite.horizon n / 3)

end Channels

def fiftySeventhEntry := Channels.price fiftySixthEntry

namespace Channels
open Octahedron

def part (l : Side) (b : Bool) := (l.filter (fun a => a.2 == b)).map Prod.fst
def side (l : Side) : Bool :=
  if (part l true).length > (part l false).length then true
  else if (part l false).length > (part l true).length then false
  else (l.headD (0,false)).2

def label (k : Nat) (C : Paint) (l : Side) : Atom :=
  let b := side l
  let s := part l b
  if k ≤ s.length then (2*(k-1)+C s,b) else (l.length-1,b)

variable {d k m : Nat} {l t : Side} {C : Paint}

theorem pieces (l) : (part l true).length + (part l false).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a,b⟩ := x
    cases b <;> simp [part] at * <;> omega

theorem big (l) : l.length ≤ 2*(part l (side l)).length := by
  have := pieces l
  unfold side
  split
  · omega
  split
  · omega
  cases (l.headD (0,false)).2 <;> omega

theorem switched (l b) : part (l.map Octahedron.flip) (!b) = part l b := by
  unfold part
  rw [List.filter_map,List.map_map]
  have h : ((fun a : Atom => a.2 == (!b)) ∘ Octahedron.flip) = fun a => a.2 == b := by
    funext a;simp [Octahedron.flip];cases a.2 <;> cases b <;> rfl
  rw [h]
  rfl

theorem chooseSide (a l) : side ((a::l).map Octahedron.flip) = !(side (a::l)) := by
  unfold side
  rw [show part ((a::l).map Octahedron.flip) true = part (a::l) false from switched _ false,
    show part ((a::l).map Octahedron.flip) false = part (a::l) true from switched _ true]
  simp only [List.map_cons,List.headD_cons,Octahedron.flip]
  repeat' first | rfl | omega | split

theorem odd (a l) : label k C ((a::l).map Octahedron.flip) = Octahedron.flip (label k C (a::l)) := by
  simp only [label,chooseSide,switched,List.length_map]
  split <;> rfl

theorem contain {x b} : x ∈ part l b ↔ (x,b) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨i,t⟩,r,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,e⟩ := List.mem_filter.mp r
    simp at e
    subst t;exact q
  intro g
  exact List.mem_map.mpr ⟨(x,b),List.mem_filter.mpr ⟨g,by simp⟩,rfl⟩

theorem good (v : valid d l) {b} (p : k ≤ (part l b).length) : batch d k (part l b) :=
  ⟨(List.filter_sublist.map Prod.fst).nodup v.2,p,fun x h => v.1 (x,b) (contain.mp h)⟩

theorem oneSign (h : (l.map Prod.fst).Nodup) {i b c}
    (p : (i,b) ∈ l) (q : (i,c) ∈ l) : b = c := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp p with rfl|p' <;> rcases List.mem_cons.mp q with e|q
    · exact (congrArg Prod.snd e).symm
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,q,rfl⟩))
    · subst a;exact False.elim (h.1 (List.mem_map.mpr ⟨(i,b),p',rfl⟩))
    exact ih h.2 p' q

theorem rule (p : assigns d k m C) : MapRule (label k C) d (2*(k-1)+m) := by
  refine ⟨odd,?_,?_⟩
  · intro a v ne
    simp only [label]
    split
    · rename_i h
      exact Nat.add_lt_add_left (p.1 _ (good v h)) _
    have := big a
    have h : 0 < a.length := List.length_pos_iff.mpr ne
    simp only
    omega
  intro a v t e ne g
  have z := big a
  have y := big t
  have t0 := List.length_pos_iff.mpr ne
  have a0 := e.length_le
  simp only [label] at g ⊢
  by_cases l : k ≤ (part a (side a)).length <;>
    by_cases r : k ≤ (part t (side t)).length <;> simp only [l,r,ite_true,ite_false] at g ⊢
  · have w := Nat.add_left_cancel g
    have eq : side a = side t := by
      apply Classical.byContradiction
      intro h
      apply p.2 _ _ (good v l) (good (portion v e) r) _ w
      intro i f b
      exact h (oneSign v.2 (contain.mp f) (e.subset (contain.mp b)))
    exact Prod.ext g eq
  · omega
  · omega
  obtain rfl := e.eq_of_length (by omega)
  rfl

theorem lower (p : assigns d k m C) : d ≤ 2*(k-1)+m := tucker (rule p)

end Channels

end
end TreeColors

/- ColorPalette.lean -/
namespace TreeColors
noncomputable section
namespace Channels

variable {d k m : Nat}

def paint (u : Nat) : Paint := fun l => minimum (fun x => x ∈ l ∨ x = u)
theorem first (u l) :
    (paint u l ∈ l ∨ paint u l = u) ∧ paint u l ≤ u ∧ ∀ x ∈ l, paint u l ≤ x := by
  obtain ⟨a,b⟩ := minimumSpec (P:=fun x => x ∈ l ∨ x = u) ⟨u,Or.inr rfl⟩
  exact ⟨a,b _ (Or.inr rfl),fun x h => b x (Or.inl h)⟩

theorem achieves (p : 0 < k) (e : 2*k ≤ d) :
    assigns d k (d-2*k+2) (paint (d-2*k+1)) := by
  let u := d-2*k+1
  constructor
  · exact fun l _ => Nat.lt_succ_of_le (first u l).2.1
  intro l r a b c g
  have i := first u l
  have j := first u r
  change paint u l = paint u r at g
  by_cases h : paint u l = u
  · have v : (l++r).Nodup :=
      List.nodup_append.mpr ⟨a.1,b.1,fun x w y s f => c x w (f.symm ▸ s)⟩
    have t (x) (w : x ∈ l++r) : u ≤ x ∧ x < d := by
      rcases List.mem_append.mp w with m|m
      · exact ⟨h ▸ i.2.2 x m,a.2.2 _ m⟩
      exact ⟨(g.symm.trans h) ▸ j.2.2 x m,b.2.2 _ m⟩
    have z : (List.range u ++ (l++r)).Nodup :=
      List.nodup_append.mpr ⟨List.nodup_range,v,fun x w y s =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.mem_range.mp w) (t _ s).1)⟩
    have q : List.range u ++ (l++r) ⊆ List.range d := by
      intro x w
      apply List.mem_range.mpr
      rcases List.mem_append.mp w with y|y
      · have := List.mem_range.mp y
        unfold u at *;omega
      exact (t _ y).2
    have o := z.length_le_of_subset q
    simp only [List.length_append,List.length_range] at o
    have := a.2.1
    have := b.2.1
    unfold u at o;omega
  have f := i.1.resolve_right h
  rw [g] at f
  exact c _ f (j.1.resolve_right (by rw [← g];exact h))

theorem exactCount (p : 0 < k) (e : 2*k ≤ d) : count d k = d-2*k+2 := by
  obtain ⟨⟨C,c⟩,q⟩ := minimumSpec (P:=fun m => ∃ f, assigns d k m f)
    ⟨_,_,achieves p e⟩
  have a := lower c
  unfold count
  exact Nat.le_antisymm (q _ ⟨_,achieves p e⟩) (by omega)

theorem many {n} (h : 64 ≤ n) :
    repeatOp PlotScale.unit (Machine.best n) n < price n := by
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have z := Intervals.exponential (by omega : 4 ≤ n) g (Machine.best n-1)
  rw [show Machine.best n-1+1 = Machine.best n by omega] at z
  have j := Dial.span h
  let w := repeatOp PlotScale.unit (Machine.best n) n
  have v : n < w := PlotScale.steps (by omega) (by omega)
  have a : 3*w ≤ 2^w := by
    have q (x) (p : 4 ≤ x) : 3*x ≤ 2^x := by
      induction p with
      | refl => decide
      | step u ih => have := Nat.pow_le_pow_right (by decide : 0 < 2) u;rw [Nat.pow_succ];omega
    exact q w (by omega)
  unfold w at a
  unfold price
  rw [exactCount (by omega) (by omega)]
  omega

end Channels

theorem fiftySixthLarge : 256 ≤ fiftySixthEntry :=
  Nat.le_trans fiftyFifthLarge (Nat.le_of_lt fiftySixthWins)

namespace PlotScale
theorem fiftySeventhJump :
    repeatOp unit (Machine.best fiftySixthEntry) fiftySixthEntry < fiftySeventhEntry :=
  Channels.many (Nat.le_trans (by decide) fiftySixthLarge)
end PlotScale

theorem fiftySeventhWins : fiftySixthEntry < fiftySeventhEntry := by
  have h := fiftySixthLarge
  have b : fiftySixthEntry < Machine.best fiftySixthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fiftySixthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fiftySixthEntry))
    PlotScale.fiftySeventhJump

end
end TreeColors

/- ColorBid.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Bid
open Machine Scan

abbrev Arena := Nat → Nat → Nat → Nat → Prop

inductive Win (T : Arena) : Nat → Prop
  | move {s} (a : Nat) (total : ∀ b, ∃ r, T s a b r)
      (next : ∀ b u, T s a b (u+1) → Win T u) : Win T s

def opening (T : Arena) (s a : Nat) :=
  (∀ b, ∃ r, T s a b r) ∧ ∀ b u, T s a b (u+1) → Win T u

def rules (g : Box) : Arena := Eval g.q g.d

def score (n : Nat) (g : Box) (k : Nat) :=
  Size n g ∧ ∃ m, Eval g.p g.e n 0 0 m ∧
    opening (rules g) (2*m) k ∧ ∀ j, opening (rules g) (2*m) j → k ≤ j

def stake (n) := peak (fun k => ∃ g, score n g k)
end Bid

def fiftyEighthEntry := Bid.stake fiftySeventhEntry

namespace Bid
open Machine Scan
inductive Fixed (T : Arena) (f : Rate) : Nat → Prop
  | play {s} (total : ∀ b, ∃ r, T s (f s) b r)
      (next : ∀ b u, T s (f s) b (u+1) → Fixed T f u) : Fixed T f s

variable {T : Arena} {f : Rate} {s : Nat}

theorem forget (w : Fixed T f s) : Win T s := by
  induction w with
  | @play t h _ ih => exact .move (f t) h ih

theorem universal (T : Arena) :
    ∃ f, ∀ s, (∃ g, Fixed T g s) → Fixed T f s := by
  have q (i) : ∃ g, (∃ h, Fixed T h i) → Fixed T g i := by
    by_cases e : ∃ h, Fixed T h i
    · exact ⟨choose e,fun _ => choose_spec e⟩
    exact ⟨fun _ => 0,fun a => False.elim (e a)⟩
  let g i := choose (q i)
  let first t := minimum (fun i => Fixed T (g i) t)
  let f : Rate := fun t => g (first t) t
  have merge (i) : ∀ t, Fixed T (g i) t → Fixed T f t := by
    induction i using Nat.strongRecOn with
    | ind i earlier =>
      intro t e
      induction e with
      | @play t reply next ih =>
        have w := minimumSpec (P:=fun j => Fixed T (g j) t) ⟨i,.play reply next⟩
        have l : first t ≤ i := w.2 i (.play reply next)
        rcases Nat.lt_or_eq_of_le l with h|h
        · exact earlier _ h _ w.1
        have eq : f t = g i t := by unfold f;rw [h]
        exact .play (by rw [eq];exact reply) (by rw [eq];exact ih)
  exact ⟨f,fun t h => merge t t (choose_spec (q t) h)⟩

theorem replace (a : Nat) (h : ¬Fixed T f s) {t} (w : Fixed T f t) :
    Fixed T (fun i => if i=s then a else f i) t := by
  induction w with
  | @play t reply next ih =>
    have e : t ≠ s := by intro e;subst t;exact h (.play reply next)
    exact .play (by rw [ite_eq_right e];exact reply) (by rw [ite_eq_right e];exact ih)

theorem strategies (T : Arena) : ∃ f, ∀ t, Win T t ↔ Fixed T f t := by
  obtain ⟨f,h⟩ := universal T
  refine ⟨f,fun t => ⟨?_,forget⟩⟩
  intro v
  induction v with
  | @move s a total _ ih =>
    by_cases e : Fixed T f s
    · exact e
    apply h
    refine ⟨fun i => if i=s then a else f i,.play ?_ ?_⟩
    · simp only [ite_true];exact total
    simp only [ite_true]
    exact fun b u p => replace a e (ih b u p)

def blocks (T : Arena) (s a b : Nat) :=
  (¬∃ r, T s a b r) ∨ ∃ u, T s a b (u+1) ∧ ¬Win T u

theorem defense (T : Arena) : ∃ g : Nat → Rate, ∀ s, ¬Win T s → ∀ a, blocks T s a (g s a) := by
  have respond (s a) : ∃ b, ¬Win T s → blocks T s a b := by
    by_cases p : Win T s
    · exact ⟨0,fun n => False.elim (n p)⟩
    apply Classical.byContradiction
    intro no
    have h (b) : ¬blocks T s a b := fun v => no ⟨b,fun _ => v⟩
    exact p (.move a (fun b => Classical.byContradiction (fun e => h b (Or.inl e)))
      (fun b u e => Classical.byContradiction (fun n => h b (Or.inr ⟨u,e,n⟩))))
  exact ⟨fun s a => choose (respond s a),fun s h a => choose_spec (respond s a) h⟩

theorem single {n g i j} (p : score n g i) (q : score n g j) : i = j := by
  obtain ⟨_,m,e,u,h⟩ := p
  obtain ⟨_,r,t,v,k⟩ := q
  obtain rfl := unique e t
  exact Nat.le_antisymm (h _ v) (k _ u)

theorem ceiling (n : Nat) : ∃ m, ∀ k, (∃ b, score n b k) → k ≤ m := by
  let l := pool n
  let boxes := l.flatMap (fun p => l.flatMap (fun e =>
    l.flatMap (fun q => l.map (Box.mk p e q))))
  obtain ⟨m,q⟩ := boundOn boxes (score n) (fun _ _ _ p r => single p r)
  refine ⟨m,?_⟩
  rintro k ⟨b,p⟩
  obtain ⟨u,v⟩ := p.1
  apply q b _ k p
  exact List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩

end Bid

end
end TreeColors

/- ColorStake.lean -/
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

/- ColorIncidence.lean -/
namespace TreeColors
noncomputable section
namespace Incidence
open Vectors

abbrev Board (d : Nat) := Vec (2^d)
inductive Vertex
  | port (i : Nat)
  | copy (mask number : Nat)
open Vertex

def allowed {d} (v : Board d) : Vertex → Prop
  | port i => i < d
  | copy a k => ∃ e : a < 2^d, k < v ⟨a,e⟩

def link : Vertex → Vertex → Prop
  | port i,copy a _ | copy a _,port i => a.testBit i = true
  | _,_ => False

structure Match {d} (v w : Board d) (f : Vertex → Vertex) : Prop where
  maps : ∀ x, allowed v x → allowed w (f x)
  inj : ∀ x y, allowed v x → allowed v y → f x = f y → x = y
  edges : ∀ x y, allowed v x → allowed v y → (link x y ↔ link (f x) (f y))

def embeds {d} (v w : Board d) := ∃ f, Match v w f
def size (n) := record (@embeds (n+2)) (fun i => Box (2*(n+2)+i))

end Incidence

def fiftyNinthEntry := Incidence.size fiftyEighthEntry

namespace Incidence
open Vectors Vertex

variable {n d : Nat} {v w : Board d} {f : Vertex → Vertex}

theorem force {d} : Inevitable (@embeds d) := by
  intro x
  obtain ⟨i,j,l,h⟩ := dickson (2^d) x
  refine ⟨i,j,l,id,⟨?_,fun _ _ _ _ p => p,fun _ _ _ _ => Iff.rfl⟩⟩
  rintro (_|⟨a,k⟩) p
  · exact p
  obtain ⟨e,b⟩ := p
  exact ⟨_,Nat.lt_of_lt_of_le b (h _)⟩

theorem best (n) : Peak (fun k => ∃ s, Avoid (@embeds (n+2))
    (fun i => Box (2*(n+2)+i)) k s) (size n) :=
  recordExact force (fun _ => boxes _ _)

theorem capacity {A : Type} {s m} {x y : Nat → A}
    (h : ∀ i, i < s → ∃ j, j < m ∧ x i = y j)
    (p : ∀ i j, i < s → j < s → x i = x j → i = j) : s ≤ m := by
  have z : ((List.range s).map x).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    exact fun r t l e => Nat.ne_of_lt l
      (p _ _ (List.mem_range.mp r) (List.mem_range.mp t) e)
  have e : (List.range s).map x ⊆ (List.range m).map y := by
    intro a r
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp r
    obtain ⟨j,q,b⟩ := h i (List.mem_range.mp t)
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr q,b.symm⟩
  simpa using z.length_le_of_subset e

def heavy (v : Board d) := ∀ i, ∀ p : i < d,
  d < v ⟨2^i,Nat.pow_lt_pow_right (by decide) p⟩

theorem ports (a : Match v w f) (g : heavy v) (i) (p : i < d) :
    ∃ j, j < d ∧ f (port i) = port j := by
  have u := a.maps (port i) p
  cases e : f (port i) with
  | port j => exact ⟨j,by rw [e] at u;exact u,rfl⟩
  | copy b t =>
    let l := fun k => copy (2^i) k
    have m (k) (h : k < d+1) : allowed v (l k) :=
      ⟨_,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ h) (g i p)⟩
    have r (k) (h : k < d+1) : ∃ j, j < d ∧ f (l k) = port j := by
      have n := (a.edges (port i) _ p (m k h)).mp (by simp [l,link])
      rw [e] at n
      have y := a.maps _ (m k h)
      cases q : f (l k) with
      | port j => exact ⟨j,by rw [q] at y;exact y,rfl⟩
      | copy => rw [q] at n;contradiction
    have t := capacity (x:=fun k => f (l k)) r (fun k s u w h => by
      have e' := a.inj _ _ (m _ u) (m _ w) h
      exact (Vertex.copy.inj e').2)
    omega

end Incidence

end
end TreeColors

/- ColorShuffle.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Incidence
open Vectors Vertex

variable {n d : Nat} {v w : Board d} {f : Vertex → Vertex} {p : Rate}

structure Shuffle (d : Nat) (f : Vertex → Vertex) (p : Rate) : Prop where
  move : ∀ i, i < d → f (port i) = port (p i)
  range : ∀ i, i < d → p i < d
  inject : ∀ i j, i < d → j < d → p i = p j → i = j

theorem find (a : Match v w f) (g : heavy v) : ∃ p, Shuffle d f p := by
  let p := fun i => if h : i < d then choose (ports a g i h) else 0
  have q (i) (h : i < d) : f (port i) = port (p i) := by
    unfold p
    rw [dite_eq_left h]
    exact (choose_spec (ports a g i h)).2
  refine ⟨p,q,?_,?_⟩
  · intro i h
    unfold p
    rw [dite_eq_left h]
    exact (choose_spec (ports a g i h)).1
  intro i j r s e
  exact Vertex.port.inj (a.inj (port i) (port j) r s (by rw [q i r,q j s,e]))

theorem onto (u : Shuffle d f p) {j} (l : j < d) : ∃ i, i < d ∧ p i = j := by
  apply Classical.byContradiction
  intro h
  have q : (j :: (List.range d).map p).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_,?_⟩
    · intro e
      obtain ⟨i,t,r⟩ := List.mem_map.mp e
      exact h ⟨i,List.mem_range.mp t,r⟩
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    exact fun r t g e => Nat.ne_of_lt g (u.inject _ _ (List.mem_range.mp r) (List.mem_range.mp t) e)
  have r : j :: (List.range d).map p ⊆ List.range d := by
    intro i v
    rcases List.mem_cons.mp v with rfl|e
    · exact List.mem_range.mpr l
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (u.range x (List.mem_range.mp t))
  have t := q.length_le_of_subset r
  simp at t;omega

theorem reflect (a : Match v w f) (u : Shuffle d f p) {b c : Fin (2^d)}
    (h : ∀ i, i < d → b.val.testBit i = c.val.testBit (p i)) : v b ≤ w c := by
  apply capacity (x:=fun k => f (copy b.val k)) (y:=copy c.val)
  · intro k v'
    have l : allowed v (copy b.val k) := ⟨b.isLt,v'⟩
    have r := a.maps _ l
    cases o : f (copy b.val k) with
    | port j =>
      rw [o] at r
      obtain ⟨i,g,e⟩ := onto u (j:=j) r
      cases a.inj _ (port i) l g (by rw [o,u.move i g,e])
    | copy m t =>
      rw [o] at r
      obtain ⟨s,y⟩ := r
      have z : m = c.val := by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases q : j < d
        · obtain ⟨i,g,rfl⟩ := onto u q
          have t := a.edges (port i) _ g l
          rw [o,u.move i g] at t
          exact (Bool.eq_iff_iff.mpr t).symm.trans (h i g)
        have bnd := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt q)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s bnd),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c.isLt bnd)]
      subst m
      exact ⟨t,y,rfl⟩
  exact fun i j r s e => (Vertex.copy.inj (a.inj _ _ ⟨b.isLt,r⟩ ⟨b.isLt,s⟩ e)).2

theorem fixed (u : Shuffle d f p) (h : ∀ i, i < d → i ≤ p i) (j) (l : j < d) : p j = j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨i,t,e⟩ := onto u l
    have y := h i t
    rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with r|r
    · have := ih i r t;omega
    exact r ▸ e

def tag {d : Nat} (i : Fin d) : Fin (2^d) :=
  ⟨2^i.val,Nat.pow_lt_pow_right (by decide) i.isLt⟩
def block {n : Nat} (j : Fin (2^n)) : Fin (2^(n+2)) :=
  ⟨4*j.val+3,by rw [Nat.pow_add];have := j.isLt;omega⟩

def pack (v : Vec (2^n)) : Board (n+2) := fun t =>
  if h : ∃ i, tag i = t then n+3+(choose h).val
  else if q : ∃ j : Fin (2^n), block j = t then v (choose q) else 0

theorem anchor (v : Vec (2^n)) (i : Fin (n+2)) : pack v (tag i) = n+3+i.val := by
  unfold pack
  have q : ∃ j, tag j = tag i := ⟨i,rfl⟩
  rw [dite_eq_left q]
  have h : (choose q).val = i.val := by
    have e : 2^(choose q).val = 2^i.val := congrArg Fin.val (choose_spec q)
    rcases Nat.lt_trichotomy (choose q).val i.val with a|a|a
    · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) a)) e)
    · exact a
    exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) a)) e.symm)
  rw [h]

theorem dataCell (v : Vec (2^n)) (j : Fin (2^n)) : pack v (block j) = v j := by
  have q : ¬∃ i, tag i = block j := by
    rintro ⟨i,e⟩
    have r : 2^i.val = 4*j.val+3 := congrArg Fin.val e
    cases h : i.val with
    | zero => rw [h,Nat.pow_zero] at r;omega
    | succ a => rw [h,Nat.pow_succ] at r;omega
  have u : ∃ i, block i = block j := ⟨j,rfl⟩
  unfold pack
  rw [dite_eq_right q,dite_eq_left u]
  have e : 4*(choose u).val+3 = 4*j.val+3 := congrArg Fin.val (choose_spec u)
  rw [show choose u = j from Fin.ext (by omega)]

theorem packed {v w : Vec (2^n)} (e : embeds (pack v) (pack w)) : Fits v w := by
  obtain ⟨f,a⟩ := e
  have g : heavy (pack v) := by
    intro i h
    change n+2 < pack v (tag ⟨i,h⟩)
    rw [anchor];omega
  obtain ⟨p,u⟩ := find a g
  have up (i) (l : i < n+2) : i ≤ p i := by
    have r : pack v (tag ⟨i,l⟩) ≤ pack w (tag ⟨p i,u.range i l⟩) := by
      apply reflect a u
      intro j b
      simp only [tag,Nat.testBit_two_pow]
      by_cases y : i=j
      · subst j;simp
      have t : p i ≠ p j := fun z => y (u.inject _ _ l b z)
      simp [t,y]
    rw [anchor,anchor] at r
    exact Nat.le_of_add_le_add_left r
  intro j
  rw [← dataCell v j,← dataCell w j]
  exact reflect a u (fun i l => by rw [fixed u up _ l])

theorem cheap {v : Vec (2^n)} {i} (q : Box (n+i) v) : Box (2*(n+2)+i) (pack v) := by
  intro r
  unfold pack
  split
  · rename_i h
    have := (choose h).isLt
    omega
  split
  · exact Nat.le_trans (q _) (by omega)
  omega

theorem payload (n) : Vectors.run (2^n) n ≤ size n := by
  obtain ⟨x,p,g⟩ := (exactRun (2^n) n).1
  exact (best n).2 _ ⟨fun i => pack (x i),fun i l => cheap (p _ l),
    fun i j a b v => g _ _ a b (packed v)⟩

theorem extra {n} (h : 4 ≤ n) : arrows n (2^n-2) n < size n := by
  have := Nat.lt_two_pow_self (n:=n)
  have r := surplus (2^n-3) 0 n h
  rw [show 2^n-3+1 = 2^n-2 by omega,show 0+(2^n-3)+3 = 2^n by omega] at r
  exact Nat.lt_of_lt_of_le r (payload n)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < size n := by
  have := Nat.lt_two_pow_self (n:=n)
  have r := surplus (n-3) (2^n-n) n h
  rw [show n-3+1 = n-2 by omega,show 2^n-n+(n-3)+3 = 2^n by omega] at r
  exact Nat.lt_of_lt_of_le r (payload n)

end Incidence

theorem fiftyEighthLarge : 256 ≤ fiftyEighthEntry :=
  Nat.le_trans fiftySeventhLarge (Nat.le_of_lt fiftyEighthWins)

namespace PlotScale
theorem fiftyNinthJump : unit fiftyEighthEntry < fiftyNinthEntry :=
  Incidence.lower (Nat.le_trans (by decide) fiftyEighthLarge)
end PlotScale

theorem fiftyNinthWins : fiftyEighthEntry < fiftyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fiftyEighthLarge)) PlotScale.fiftyNinthJump

end
end TreeColors

/- ColorOpen.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace OpenSet
open Blocks Ramsey

variable {U : Collection} {A : Type}
abbrev tail (x : Rate) := fun i => x (i+1)

def obey (test : A → SetN) (advance : A → Nat → A) : Nat → A → Rate → Prop
  | 0,_,_ => True
  | k+1,a,x => test a (x 0) ∧ obey test advance k (advance a (x 0)) (tail x)

theorem fusion (u : Ultra U) (test : A → SetN) (advance : A → Nat → A)
    (good : ∀ a, U (test a)) (initial : List A) :
    ∃ f, Increases f ∧ ∀ g, Increases g → ∀ a ∈ initial, ∀ k, obey test advance k a (f ∘ g) := by
  have pick (P : Nat × List A) : ∃ n, P.1 ≤ n ∧ ∀ a ∈ P.2, test a n := by
    have t : From U (P.2.map test) := by
      intro p h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact good _
    obtain ⟨n,v,e⟩ := u.joint _ t P.1
    exact ⟨n,v,fun a l => e _ (List.mem_map.mpr ⟨a,l,rfl⟩)⟩
  let move := fun P : Nat × List A =>
    let n := choose (pick P)
    (n+1,P.2 ++ P.2.map (fun a => advance a n))
  let s := fun i => repeatOp move i (0,initial)
  let f := fun i => choose (pick (s i))
  have ab (i) : f i < f (i+1) := (choose_spec (pick (s (i+1)))).1
  have keep {a i j} (h : i ≤ j) (l : a ∈ (s i).2) : a ∈ (s j).2 := by
    induction h with
    | refl => exact l
    | step _ ih => exact List.mem_append_left _ ih
  have walk (k a g) (v : Increases g) (l : a ∈ (s (g 0)).2) :
      obey test advance k a (f ∘ g) := by
    induction k generalizing a g with
    | zero => trivial
    | succ k ih =>
      refine ⟨(choose_spec (pick (s (g 0)))).2 _ l,?_⟩
      apply ih _ (tail g) (fun _ _ h => v (Nat.succ_lt_succ h))
      exact keep (show g 0+1 ≤ g (0+1) from v (Nat.lt_succ_self _))
        (List.mem_append_right _ (List.mem_map.mpr ⟨a,l,rfl⟩))
  exact ⟨f,increasesOfStep ab,fun g v a l k => walk k a g v (keep (Nat.zero_le _) l)⟩

abbrev Event := Rate → Prop
def sectionAt (P : Event) (a : Nat) : Event := fun x => P (fun i => match i with
  | 0 => a
  | j+1 => x j)
def openEvent (P : Event) := ∀ x, P x → ∃ k, ∀ y, Agree k x y → P y

inductive Plan (U : Collection) : Event → Type
  | done {P} (h : ∀ x, P x) : Plan U P
  | ask {P} (s : SetN) (u : U s) (child : ∀ a, s a → Plan U (sectionAt P a)) : Plan U P

inductive Task (U : Collection)
  | yes (P : Event) (p : Plan U P)
  | no (P : Event) (p : ¬Nonempty (Plan U P))

def request : Task U → SetN
  | .yes _ (.done _) => fun _ => True
  | .yes _ (.ask s _ _) => s
  | .no P _ => fun a => ¬Nonempty (Plan U (sectionAt P a))

def proceed : Task U → Nat → Task U
  | .yes P (.ask s t child),a =>
      if h : s a then .yes _ (child a h) else .yes P (.ask s t child)
  | .no P p,a =>
      if h : ¬Nonempty (Plan U (sectionAt P a)) then .no _ h else .no P p
  | t,_ => t

theorem large (u : Ultra U) (t : Task U) : U (request t) := by
  cases t with
  | yes P p =>
    cases p with
    | done => exact u.all (fun _ => trivial)
    | ask s a => exact a
  | no P h =>
    have w : ¬U (fun a => Nonempty (Plan U (sectionAt P a))) :=
      fun s => h ⟨.ask _ s (fun _ e => Classical.choice e)⟩
    exact u.compl w

theorem composePrefix (P : Event) (x : Rate) :
    sectionAt P (x 0) (tail x) = P x := by
  unfold sectionAt
  congr 1
  funext i;cases i <;> rfl

theorem yes {P} (p : Plan U P) {x}
    (v : ∀ k, obey request proceed k (.yes P p) x) : P x := by
  induction p generalizing x with
  | done h => exact h _
  | @ask P s t child ih =>
    have g : s (x 0) := (v 1).1
    rw [← composePrefix P x]
    apply ih _ g
    intro k
    have w := (v (k+1)).2
    rw [proceed,dite_eq_left g] at w
    exact w

theorem no {P : Event} (p : ¬Nonempty (Plan U P)) {x k}
    (v : obey request proceed k (.no P p) x) (a : ∀ y, Agree k x y → P y) : False := by
  induction k generalizing P x with
  | zero => exact p ⟨.done (fun y => a y (fun _ r => False.elim (by omega)))⟩
  | succ k ih =>
    have g : ¬Nonempty (Plan U (sectionAt P (x 0))) := v.1
    have w := v.2
    rw [proceed,dite_eq_left g] at w
    apply ih g w
    intro y r
    apply a
    rintro (_|i) l
    · rfl
    exact r _ (Nat.lt_of_succ_lt_succ l)

def same (P : Event) (f : Rate) :=
  ∀ x y, Increases x → Increases y → (P (f ∘ x) ↔ P (f ∘ y))

theorem galvin (tests : List Event) (o : ∀ P ∈ tests, openEvent P) :
    ∃ f, Increases f ∧ ∀ P ∈ tests, same P f := by
  obtain ⟨U,u,_⟩ := idempotent
  let init : Event → Task U := fun P =>
    if p : Nonempty (Plan U P) then .yes _ (Classical.choice p) else .no _ p
  obtain ⟨f,v,h⟩ := fusion u request proceed (large u) (tests.map init)
  refine ⟨f,v,?_⟩
  intro P t
  have q (x) (a : Increases x) : P (f ∘ x) ↔ Nonempty (Plan U P) := by
    have r := h x a _ (List.mem_map.mpr ⟨P,t,rfl⟩)
    by_cases b : Nonempty (Plan U P)
    · unfold init at r
      rw [dite_eq_left b] at r
      exact ⟨fun _ => b,fun _ => yes _ r⟩
    unfold init at r
    rw [dite_eq_right b] at r
    refine ⟨?_,fun a => False.elim (b a)⟩
    intro s
    obtain ⟨k,e⟩ := o P t _ s
    exact False.elim (no b (r k) e)
  exact fun x y a b => (q x a).trans (q y b).symm

end OpenSet

end
end TreeColors

/- ColorBeacons.lean -/
namespace TreeColors
noncomputable section
namespace Beacons
open Ramsey Machine Scan OpenSet

def total (x : Rate) : Rate
  | 0 => x 1
  | j+1 => total x j + x (j+2)
def fires (n : Nat) (b : Box) (x : Rate) :=
  ∃ m, Eval b.p b.e n 0 0 m ∧ ∃ j, Eval b.q b.d m (total x j) (x 0) 0
def steady (n : Nat) (x : Rate) :=
  Increases x ∧ ∀ b, Size n b → same (fires n b) x
def start (n) := minimum (fun k => ∃ x, steady n x ∧ x n = k)

end Beacons

def sixtiethEntry := Beacons.start fiftyNinthEntry

namespace Beacons
open Ramsey Machine Scan OpenSet

theorem determined {x y : Rate} {j} (p : Agree (j+2) x y) : total x j = total y j := by
  induction j with
  | zero => exact p 1 (by decide)
  | succ j ih =>
    rw [total,total,p (j+2) (by omega),ih (fun i h => p i (by omega))]

theorem visible (n b) : openEvent (fires n b) := by
  rintro x ⟨m,a,j,e⟩
  refine ⟨j+2,fun y l => ⟨m,a,j,?_⟩⟩
  rw [← determined l,← l 0 (by omega)]
  exact e

theorem first (n) : (∃ x, steady n x ∧ x n = start n) ∧ ∀ y, steady n y → start n ≤ y n := by
  let l := pool n
  let boxes := l.flatMap (fun p => l.flatMap (fun e =>
    l.flatMap (fun q => l.map (Box.mk p e q))))
  have tests (b) (s : Size n b) : fires n b ∈ boxes.map (fires n) := by
    obtain ⟨u,v⟩ := s
    refine List.mem_map.mpr ⟨b,?_,rfl⟩
    exact List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
        ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩
  obtain ⟨x,p,t⟩ := galvin (boxes.map (fires n)) (by
    intro P q
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp q
    exact visible n b)
  have u : steady n x := ⟨p,fun b s => t _ (tests b s)⟩
  obtain ⟨g,v⟩ := minimumSpec (P:=fun k => ∃ y, steady n y ∧ y n = k) ⟨_,x,u,rfl⟩
  exact ⟨g,fun _ e => v _ ⟨_,e,rfl⟩⟩

theorem skips {i j : Nat} (p : i ≤ j) :
    Increases (fun k => if k=0 then i else j+k) := by
  apply increasesOfStep
  intro t
  split <;> simp <;> omega

theorem tailPrice (x : Rate) (j) : x 1 ≤ total x j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem forced {x : Rate} (h : Increases x) (g : Rate)
    (u : same (fun y => y 1 ≤ g (y 0)) x) (i) : g (x i) < x (i+1) := by
  let j := i+g (x i)
  have a := u (fun k => i+k) (fun k => if k=0 then i else j+k)
    (fun _ _ p => Nat.add_lt_add_left p _) (skips (by unfold j;omega))
  simp at a
  have b := Front.order h (j+1)
  apply Nat.lt_of_not_ge
  intro e
  have := a.mp e
  unfold j at *
  omega

end Beacons

end
end TreeColors

/- ColorOpenPrice.lean -/
namespace TreeColors
noncomputable section
namespace Beacons
open Ramsey Machine Scan OpenSet Expr PlotScale

def probe (v : Expr) := call zero (inc y) (call v zero v)
def shift := inc (inc (inc (inc z)))
def tall (p e v : Expr) : Box := ⟨p,e,Bid.proc,probe v⟩

theorem detects {n p e m v} (u : Eval p e n 0 0 m) (r : Size n (tall p e v))
    (g : Rate) (h : ∀ s, 4 ≤ g s) (a : ∀ b c, Eval Bid.proc v m b c (g c))
    {f} (w : steady n f) (i) : Stair.layer 1 (g (f i)) < f (i+1) := by
  have checks (t) (j) :
      Eval Bid.proc (probe v) m (total t j) (t 0) (total t j - Stair.layer 1 (g (t 0))) :=
    .run .lit (.up .vy) (.run (a _ _) .lit (a _ _) (Bid.outer (h _) _)) (Bid.sub _ _)
  have eq : fires n (tall p e v) = (fun t => t 1 ≤ Stair.layer 1 (g (t 0))) := by
    funext t
    apply propext
    constructor
    · rintro ⟨b,z,j,k⟩
      obtain rfl := unique z u
      have d := unique k (checks t j)
      exact Nat.le_trans (tailPrice t j) (Nat.le_of_sub_eq_zero d.symm)
    intro l
    have d := checks t 0
    rw [Nat.sub_eq_zero_of_le (show total t 0 ≤ _ from l)] at d
    exact ⟨_,u,0,d⟩
  have b := w.2 _ r
  rw [eq] at b
  exact forced w.1 (fun j => Stair.layer 1 (g j)) b i

def floor (n j) := repeatOp (Stair.layer 1) j (Machine.best n)
def chain (n) := floor n (n-1)

theorem base {n} (h : 256 ≤ n) : n < Machine.best n :=
  Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx

theorem ahead {n} (h : 256 ≤ n) (i) : n < floor n i :=
  Nat.lt_of_lt_of_le (base h) (Nat.le_trans (Nat.le_add_right _ _)
    (Stair.iterUp (Stair.grows 1) (by have := base h;omega) _))

theorem fast {n f} (h : 256 ≤ n) (v : steady n f) {j} (p : 0 < j) : floor n j < f j := by
  obtain ⟨a,b,c,t⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have g := base h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  induction k with
  | zero =>
    exact detects t (v:=x)
      ⟨c,Nat.le_trans (by decide +kernel : cost Bid.proc + cost (probe x) ≤ 256) h⟩
      (fun _ => Machine.best n) (by intro;omega) (fun _ _ => .vx) v 0
  | succ k ih =>
    have a' := detects t (v:=shift)
      ⟨c,Nat.le_trans (by decide +kernel : cost Bid.proc + cost (probe shift) ≤ 256) h⟩
      (fun z => z+4) (by intro;omega) (fun _ _ => .up (.up (.up (.up .vz)))) v (k+1)
    specialize ih (Nat.succ_pos _)
    change floor n (k+1) < f (k+1) at ih
    have u := ahead h (k+1)
    exact Nat.lt_of_le_of_lt (Stair.mono 1 (floor n (k+1)) (f (k+1)+4) (by omega) (by omega)) a'

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (chain n) n < start n := by
  obtain ⟨x,v,b⟩ := (first n).1
  have q := fast h v (show 0 < n by omega)
  rw [b] at q
  have m : n < chain n := ahead h _
  have e : floor n n = repeatOp unit (chain n) (chain n) := by
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rfl
  rw [e] at q
  exact Nat.lt_of_le_of_lt (iterMono (by omega) (Nat.le_of_lt m) _) q

end Beacons

theorem fiftyNinthLarge : 256 ≤ fiftyNinthEntry :=
  Nat.le_trans fiftyEighthLarge (Nat.le_of_lt fiftyNinthWins)

namespace PlotScale
theorem sixtiethJump : repeatOp unit (Beacons.chain fiftyNinthEntry) fiftyNinthEntry < sixtiethEntry :=
  Beacons.lower fiftyNinthLarge
end PlotScale

theorem sixtiethWins : fiftyNinthEntry < sixtiethEntry := by
  have h := fiftyNinthLarge
  have b : fiftyNinthEntry < Beacons.chain fiftyNinthEntry := Beacons.ahead h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Beacons.chain fiftyNinthEntry))
    PlotScale.sixtiethJump

end
end TreeColors

/- ColorDice.lean -/
namespace TreeColors
noncomputable section
namespace Dice

abbrev Weights := Nat → Int
def point (j : Nat) := ((2^j : Nat) : Int)
def moment (f : Weights) (j : Nat) : Nat → Int
  | 0 => 0
  | m+1 => moment f j m + f m * (point m)^j
def faces (f : Weights) : Nat → Nat
  | 0 => 0
  | m+1 => faces f m + (f m).natAbs
def equal (d : Nat) (f : Weights) :=
  ∀ j, j ≤ d → moment f j (d+2) = 0
def possible (d k : Nat) :=
  ∃ f, equal d f ∧ 0 < k ∧ faces f (d+2) = 2*k
def least (d) := minimum (possible d)
def cost (n) := least (Suite.horizon n)

end Dice

def sixtyFirstEntry := Dice.cost sixtiethEntry

namespace Dice

theorem twice (f : Weights) (k) :
    (faces f k : Int) + moment f 0 k = 2 * (Lot.sum (List.range k) (fun i => (f i).toNat) : Nat) := by
  induction k with
  | zero => simp [faces,moment,Lot.sum]
  | succ k ih =>
    rw [faces,moment,Int.pow_zero,Int.mul_one,List.range_succ]
    simp only [Lot.sum,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at *
    omega

theorem fair {d k f} (h : equal d f) (u : faces f (d+2) = 2*k) :
    Lot.sum (List.range (d+2)) (fun i => (f i).toNat) = k ∧
    Lot.sum (List.range (d+2)) (fun i => (-f i).toNat) = k := by
  have q := twice f (d+2)
  rw [h 0 (Nat.zero_le _),u] at q
  have r (m) : faces f m = Lot.sum (List.range m) (fun i => (f i).toNat) +
      Lot.sum (List.range m) (fun i => (-f i).toNat) := by
    induction m with
    | zero => simp [faces,Lot.sum]
    | succ m ih =>
      rw [faces,List.range_succ]
      simp only [Lot.sum,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero] at *
      omega
  have t := r (d+2)
  omega

theorem points (j) : point (j+1) = point j * 2 := by simp [point,Int.pow_succ]

theorem remove (f : Weights) (a : Int) (k j) :
    moment (fun i => (a-point i)*f i) j k = a * moment f j k - moment f (j+1) k := by
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    rw [moment,ih,moment,moment,Int.pow_succ]
    grind

theorem linear (f g : Weights) (a : Int) (k j) :
    moment (fun i => f i - a*g i) j k = moment f j k - a * moment g j k := by
  induction k with
  | zero => simp [moment]
  | succ k ih => rw [moment,ih,moment,moment];grind

theorem nonsingular (m) (f : Weights) (h : ∀ j, j < m → moment f j m = 0) :
    ∀ i, i < m → f i = 0 := by
  induction m generalizing f with
  | zero => omega
  | succ m ih =>
    let g : Weights := fun i => (point m - point i)*f i
    have z (j) (a : j < m) : moment g j m = 0 := by
      have x := h j (by omega)
      have y := h (j+1) (by omega)
      unfold g
      rw [remove]
      rw [moment] at x y
      rw [Int.pow_succ] at y
      grind
    have r (i) (l : i < m) : f i = 0 := by
      have q := ih g z i l
      have p : point i < point m := Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by decide) l)
      exact (Int.mul_eq_zero.mp q).resolve_left (by omega)
    have s (j) (a : j ≤ m) : moment f 0 j = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [moment,r _ (by omega),ih (by omega)];simp
    intro i a
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with l|l
    · exact r _ l
    subst i
    have q := h 0 (Nat.succ_pos _)
    rw [moment,s _ (Nat.le_refl _),Int.pow_zero,Int.mul_one,Int.zero_add] at q
    exact q

end Dice

end
end TreeColors

/- ColorDiceWeights.lean -/
namespace TreeColors
noncomputable section
namespace Dice

def shift (f : Weights) : Weights
  | 0 => 0
  | i+1 => f i
def grow (j : Nat) (f : Weights) : Weights :=
  fun i => shift f i - point j*f i
def poly : Nat → Weights
  | 0 => fun i => if i=0 then 1 else 0
  | j+1 => grow j (poly j)
def want : Rate
  | 0 => 1
  | j+1 => (1+2^(j+1))*want j

theorem top (r) : poly r r = 1 ∧ ∀ i, r < i → poly r i = 0 := by
  induction r with
  | zero => simp [poly];intro i h;omega
  | succ r ih =>
    rw [poly]
    constructor
    · rw [grow,shift,ih.1,ih.2 r.succ (by omega)];simp
    rintro (_|i) l
    · omega
    rw [grow,shift,ih.2 _ (by omega),ih.2 _ (by omega)]
    simp

theorem raised (f : Weights) (j k) :
    moment (shift f) j (k+1) = point j * moment f j k := by
  induction k with
  | zero => simp [moment,shift]
  | succ k ih =>
    rw [moment,ih,moment,points,shift,Int.mul_pow]
    simp only [point,Int.natCast_pow,Int.cast_ofNat_Int]
    grind

theorem product (r j) : moment (poly (r+1)) j (r+2) =
    (point j - point r) * moment (poly r) j (r+1) := by
  have e : moment (poly r) j (r+2) = moment (poly r) j (r+1) := by
    rw [moment,(top r).2 _ (by omega)]
    simp
  rw [poly]
  unfold grow
  rw [linear,raised,e]
  grind

theorem roots (r j) (h : j < r) : moment (poly r) j (r+1) = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [product]
    by_cases b : j = r
    · simp [b]
    rw [ih (by omega),Int.mul_zero]

def alt (f : Weights) : Nat → Int
  | 0 => 0
  | i+1 => f i - alt f i

theorem triangle (f : Weights) (m) : (alt f m).natAbs ≤ faces f m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [alt,faces]
    exact Nat.le_trans (Int.natAbs_sub_le _ _) (by omega)

theorem moving (f : Weights) (m) : alt (shift f) (m+1) = alt f m ∧
    faces (shift f) (m+1) = faces f m := by
  induction m with
  | zero => simp [shift,alt,faces]
  | succ m ih => rw [alt,faces,shift,ih.1,ih.2];exact ⟨rfl,rfl⟩

theorem combined (g f : Weights) (a : Int) (m) :
    alt (fun i => g i - a*f i) m = alt g m - a*alt f m ∧
    faces (fun i => g i - a*f i) m ≤ faces g m + a.natAbs * faces f m := by
  induction m with
  | zero => simp [alt,faces]
  | succ m ih =>
    rw [alt,alt,alt,faces,faces,faces,ih.1,Nat.mul_add]
    constructor
    · grind
    have q := Int.natAbs_sub_le (g m) (a*f m)
    rw [Int.natAbs_mul] at q
    omega

theorem count (r) :
    alt (poly (r+1)) (r+2) = 2*(want r : Int) ∧ faces (poly (r+1)) (r+2) = 2*want r := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    have p := combined (shift (poly (r+1))) (poly (r+1)) (point (r+1)) (r+3)
    obtain ⟨e,u⟩ := moving (poly (r+1)) (r+2)
    have v : alt (poly (r+1)) (r+3) = 0 - 2*(want r : Int) := by
      rw [alt,(top (r+1)).2 _ (by omega),ih.1]
    have y : faces (poly (r+1)) (r+3) = 2*want r := by
      rw [faces,(top (r+1)).2 _ (by omega),ih.2];simp
    rw [e,u,v,y,ih.1,ih.2] at p
    change alt (poly (r+2)) (r+3) = _ ∧ faces (poly (r+2)) (r+3) ≤ _ at p
    have c : alt (poly (r+2)) (r+3) = 2*(want (r+1) : Int) := by
      rw [p.1,want]
      simp only [point,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
      grind
    refine ⟨c,Nat.le_antisymm (Nat.le_trans p.2 ?_) ?_⟩
    · rw [point,Int.natAbs_natCast,want]
      grind
    have q := triangle (poly (r+2)) (r+3)
    rw [c,Int.natAbs_mul,Int.natAbs_natCast] at q
    exact q

theorem oneDim {d f} (p : equal d f) (i) (u : i < d+2) :
    f i = f (d+1)*poly (d+1) i := by
  let c := f (d+1)
  let g : Weights := fun j => f j - c * poly (d+1) j
  have topZero : g (d+1) = 0 := by simp [g,c,(top _).1]
  have h (j) (l : j < d+1) : moment g j (d+1) = 0 := by
    have q : moment g j (d+2) = 0 := by
      unfold g
      rw [linear,p j (by omega),roots _ _ l]
      simp
    rw [moment,topZero] at q
    simpa using q
  have w : g i = 0 := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with l|l
    · exact nonsingular _ _ h _ l
    exact l.symm ▸ topZero
  exact Int.sub_eq_zero.mp w

theorem multiples {d f} (p : equal d f) :
    faces f (d+2) = (f (d+1)).natAbs * (2*want d) := by
  suffices ∀ m, m ≤ d+2 → faces f m = (f (d+1)).natAbs * faces (poly (d+1)) m by
    rw [this (d+2) (Nat.le_refl _),(count _).2]
  intro m h
  induction m with
  | zero => simp [faces]
  | succ m ih =>
    rw [faces,faces,ih (by omega),oneDim p m h,Int.natAbs_mul,Nat.mul_add]

theorem positive (d) : 0 < want d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih => exact Nat.mul_pos (Nat.add_pos_left Nat.zero_lt_one _) ih

theorem best (d) : least d = want d := by
  have w : possible d (want d) := ⟨poly (d+1),fun j h => roots _ j (by omega),positive d,(count d).2⟩
  obtain ⟨⟨f,u,v,q⟩,z⟩ := minimumSpec (P:=possible d) ⟨_,w⟩
  rw [multiples u] at q
  have r : 0 < (f (d+1)).natAbs := by
    by_cases h : (f (d+1)).natAbs=0
    · rw [h,Nat.zero_mul] at q;omega
    omega
  have t := Nat.le_mul_of_pos_left (2*want d) r
  unfold least
  exact Nat.le_antisymm (z _ w) (by omega)

theorem size (d) : 2^d ≤ want d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d _ =>
    rw [want]
    exact Nat.le_trans (Nat.le_add_left _ 1) (Nat.le_mul_of_pos_right _ (positive _))

theorem lower {n} (h : 64 ≤ n) :
    repeatOp PlotScale.unit (Machine.best n) n < cost n := by
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have q := Dial.span h
  have a := PlotScale.iterMono (by omega : 4 ≤ n) (Nat.le_of_lt g) (Machine.best n)
  rw [cost,best]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : _ < Suite.horizon n)
    (Nat.le_of_lt Nat.lt_two_pow_self)) (size _)

end Dice

theorem sixtiethLarge : 256 ≤ sixtiethEntry :=
  Nat.le_trans fiftyNinthLarge (Nat.le_of_lt sixtiethWins)

namespace PlotScale
theorem sixtyFirstJump :
    repeatOp unit (Machine.best sixtiethEntry) sixtiethEntry < sixtyFirstEntry :=
  Dice.lower (Nat.le_trans (by decide) sixtiethLarge)
end PlotScale

theorem sixtyFirstWins : sixtiethEntry < sixtyFirstEntry := by
  have h := sixtiethLarge
  have b : sixtiethEntry < Machine.best sixtiethEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < sixtiethEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best sixtiethEntry))
    PlotScale.sixtyFirstJump

end
end TreeColors

/- ColorLamps.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Lamps

abbrev Word := List Nat
abbrev Point := Word × Nat
abbrev Site := Point × Bool
def inflate : Word → Word
  | [] => []
  | 0::l => 0::inflate l
  | (j+1)::l => (j+1)::j::inflate l

def up (f : Word → Word) : Point → Point
  | (w,0) => (f w,0)
  | (w,k+1) => if ∃ v, f v = w then (w,k+1) else (w,k)
def down (f : Word → Word) (p : Point) : Point :=
  if h : ∃ v, f v = p.1 then
    if p.2 = 0 then (choose h,0) else p
  else (p.1,p.2+1)

def origin : Point := ([],0)
def lamp (x : Point) : Site → Site := fun s =>
  (s.1,if s.1 = x then !s.2 else s.2)
def walk (f : Point → Point) : Site → Site := fun s => (f s.1,s.2)

def out (rigid : Bool) (i : Nat) : Point → Point :=
  if rigid then up (List.cons i) ∘ down inflate else up (List.cons i)
def back (rigid : Bool) (i : Nat) : Point → Point :=
  if rigid then up inflate ∘ down (List.cons i) else down (List.cons i)

inductive Key where
  | push (i : Nat)
  | pop (i : Nat)
  | tap

def act (b : Bool) : Key → Site → Site
  | .push i => walk (out b i)
  | .pop i => walk (back b i)
  | .tap => lamp origin

def play (b : Bool) : List Key → Site → Site
  | [] => id
  | k::l => play b l ∘ act b k

def reaches (b) (w) (k) :=
  ∃ l, l.length = k ∧ play b l = lamp (w,0)
def price (b w) := minimum (reaches b w)
def goal (n : Nat) := List.replicate (n+1) (n+1)
def expense (n) := price true (goal n)
end Lamps

def sixtySecondEntry := Lamps.expense sixtyFirstEntry

namespace Lamps

def oneToOne (f : Word → Word) := ∀ {v w}, f v = f w → v = w

theorem consInject (i : Nat) : oneToOne (List.cons i) :=
  fun e => (List.cons.inj e).2

theorem inject : oneToOne inflate := by
  intro v w
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact fun _ => rfl
    | cons i w => cases i <;> simp [inflate]
  | cons i v ih =>
    cases w with
    | nil => cases i <;> simp [inflate]
    | cons j w =>
      cases i <;> cases j <;> simp [inflate] <;> grind

theorem undo {f} (h : oneToOne f) (p : Point) : down f (up f p) = p := by
  obtain ⟨w,k⟩ := p
  cases k with
  | zero =>
    have g : ∃ v, f v = f w := ⟨w,rfl⟩
    simp only [up,down,dite_eq_left g,ite_true]
    rw [h (choose_spec g)]
  | succ k =>
    by_cases g : ∃ v, f v = w
    · simp [up,down,g]
    simp [up,down,g]

theorem redo (f) (p : Point) : up f (down f p) = p := by
  obtain ⟨w,k⟩ := p
  by_cases g : ∃ v, f v = w
  · cases k with
    | zero => simp [up,down,g,choose_spec g]
    | succ k => simp [up,down,g]
  simp [up,down,g]

theorem cancel (b i x) : back b i (out b i x) = x := by
  cases b <;> simp [back,out,undo (consInject i),redo]

theorem restore (b i x) : out b i (back b i x) = x := by
  cases b <;> simp [back,out,undo inject,redo]

def next (b : Bool) (w : Word) := if b then inflate w else w
def measures (b : Bool) (c : Word → Nat) :=
  c [] = 0 ∧ ∀ i w, c (i::w) = c (next b w) + 1

theorem front (b i w) : back b i (i::w,0) = (next b w,0) := by
  have q : down (List.cons i) (i::w,0) = (w,0) := undo (consInject i) (w,0)
  cases b <;> simp [back,q,next,up]

theorem append (b l r s) : play b (l++r) s = play b r (play b l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

theorem wrap {b w k} (h : reaches b (next b w) k) (i) : reaches b (i::w) (k+2) := by
  obtain ⟨l,p,e⟩ := h
  refine ⟨.pop i :: (l++[.push i]),by simp [p],?_⟩
  funext s
  obtain ⟨x,t⟩ := s
  rw [play,Function.comp_apply,append,e]
  have u : back b i x = (next b w,0) ↔ x = (i::w,0) := by
    rw [← front b i w]
    exact ⟨fun q => by simpa [restore] using congrArg (out b i) q,congrArg _⟩
  simp [act,play,walk,lamp,restore,u]

variable {b : Bool} {c : Word → Nat}
theorem attain (h : measures b c) (w) : reaches b w (2*c w+1) := by
  generalize e : c w = m
  induction m using Nat.strongRecOn generalizing w with
  | ind m ih =>
    cases w with
    | nil =>
      rw [h.1] at e
      exact ⟨[.tap],by simp; omega,rfl⟩
    | cons i w =>
      rw [h.2] at e
      have a := wrap (w:=w) (ih (c (next b w)) (by omega) _ rfl) i
      rwa [show 2*m+1=2*c (next b w)+1+2 by omega]

def near (x y : Nat) := x ≤ y+1 ∧ y ≤ x+1
theorem forward (h : measures b c) (x : Point) (i) :
    near (c x.1) (c (out b i x).1) := by
  obtain ⟨w,k⟩ := x
  cases b with
  | false =>
    cases k with
    | zero => simp [near,out,up,h.2,next]; omega
    | succ k =>
      simp [out,up]
      split <;> simp [near]
  | true =>
    by_cases v : ∃ y, inflate y = w
    · cases k with
      | zero =>
        have t := h.2 i (choose v)
        simp [next,choose_spec v] at t
        simp [out,up,down,v,near,t]; omega
      | succ k =>
        simp [out,up,down,v]
        split <;> simp [near]
    simp [out,up,down,v]
    split <;> simp [near]

def height (c : Word → Nat) (s : Site) := c s.1.1

theorem unitCost (h : measures b c) (k : Key) (x : Site) :
    near (height c x) (height c (act b k x)) ∧
    (x.2 ≠ (act b k x).2 → height c x = 0 ∧ height c (act b k x) = 0) := by
  cases k with
  | push i => exact ⟨forward h x.1 i,fun e => absurd rfl e⟩
  | pop i =>
    have u := forward h (back b i x.1) i
    rw [restore] at u
    exact ⟨⟨u.2,u.1⟩,fun e => absurd rfl e⟩
  | tap =>
    by_cases e : x.1 = origin
    · simp [act,lamp,height,e,origin,h.1,near]
    simp [act,lamp,height,e,near]

theorem trip (h : measures b c) (l) (x) :
    height c (play b l x) ≤ height c x + l.length ∧
    (x.2 ≠ (play b l x).2 → height c x + height c (play b l x) + 1 ≤ l.length) := by
  induction l generalizing x with
  | nil => simp [play]
  | cons k l ih =>
    specialize ih (act b k x)
    rw [play,Function.comp_apply,List.length_cons]
    obtain ⟨⟨u,v⟩,p⟩ := unitCost h k x
    refine ⟨by omega,fun d => ?_⟩
    by_cases e : x.2 = (act b k x).2
    · have g := ih.2 (e ▸ d)
      omega
    have g := p e
    omega

theorem optimal (h : measures b c) (w) : price b w = 2*c w+1 := by
  obtain ⟨⟨l,p,e⟩,t⟩ := minimumSpec (P:=reaches b w) ⟨_,attain h w⟩
  apply Nat.le_antisymm (t _ (attain h w))
  have r := (trip h l ((w,0),false)).2
  rw [e] at r
  simp [lamp,height] at r
  omega

theorem plain (n) : price false (goal n) = 2*(n+1)+1 := by
  have h : measures false List.length := ⟨rfl,fun _ _ => rfl⟩
  simp [optimal h,goal]

end Lamps

end
end TreeColors

/- ColorGrowthWord.lean -/
namespace TreeColors
noncomputable section
namespace Lamps

def clock : Nat → Rate
  | 0 => fun t => t+1
  | j+1 => fun t => repeatOp (fun x => clock j x + 1) t 1
def endTime : Word → Rate
  | [] => id
  | i::w => fun t => endTime w (clock i t)
def cuts (w : Word) := endTime w 0

theorem step (j t) : clock (j+1) (t+1) = clock j (clock (j+1) t) + 1 := rfl
theorem dawn (j) : clock j 0 = 1 := by cases j <;> rfl

theorem advance (w t) : endTime (inflate w) t + 1 = endTime w (t+1) := by
  induction w generalizing t with
  | nil => rfl
  | cons i w ih =>
    cases i with
    | zero => exact ih (t+1)
    | succ j => exact ih (clock j (clock (j+1) t))

theorem valid : measures true cuts := by
  refine ⟨rfl,fun i w => ?_⟩
  simp only [cuts,endTime,dawn,next,ite_true]
  exact (advance w 0).symm

theorem repeated (m i t) :
    endTime (List.replicate m i) t = repeatOp (clock i) m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,Vectors.turn]
    exact ih _

theorem sharp (n) :
    expense n = 2*repeatOp (clock (n+1)) (n+1) 0+1 := by
  rw [expense,goal,optimal valid,cuts,repeated]

theorem tick (i t) : t < clock i t := by
  induction i generalizing t with
  | zero => exact Nat.lt_succ_self _
  | succ i ih =>
    induction t with
    | zero => rw [dawn]; decide
    | succ t h => rw [step]; have := ih (clock (i+1) t); omega

theorem fast (i t) : 2*t+1 ≤ clock (i+1) t := by
  induction t with
  | zero => rw [dawn]; decide
  | succ t h => rw [step]; have := tick i (clock (i+1) t); omega

theorem grows (i) : Increases (clock (i+1)) := by
  apply increasesOfStep
  intro t
  rw [step]
  have := tick i (clock (i+1) t)
  omega

theorem dominates (i x t) (h : 2*x+1 ≤ t) :
    2*Vectors.finish i x+1 ≤ clock (i+1) t := by
  induction i generalizing x t with
  | zero =>
    have := fast 0 t
    simp only [Vectors.finish]
    omega
  | succ i ih =>
    have a (k) : 2*repeatOp (Vectors.finish i) k x + 1 ≤ clock (i+2) (x+k) := by
      induction k with
      | zero => exact fast _ _
      | succ k b =>
        have := ih _ _ b
        rw [repeatOp, ← Nat.add_assoc,step]
        exact Nat.le.step this
    have g := a (x+1)
    exact Nat.le_trans g (Ramsey.weak (grows _) (by omega))

theorem warmup (i j) : 2^j ≤ repeatOp (clock (i+1)) j 0+1 := by
  induction j with
  | zero => exact Nat.le_refl 1
  | succ j ih =>
    have := fast i (repeatOp (clock (i+1)) j 0)
    rw [Nat.pow_succ,repeatOp]
    omega

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < expense n := by
  have z : 2*n+2 ≤ 2^n := by
    induction h with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ]; omega
  have q := warmup n n
  have a := dominates n n (repeatOp (clock (n+1)) n 0) (by omega)
  have := Reactor.payoff h
  rw [sharp,repeatOp]
  omega
end Lamps

theorem sixtyFirstLarge : 256 ≤ sixtyFirstEntry :=
  Nat.le_trans sixtiethLarge (Nat.le_of_lt sixtyFirstWins)

namespace PlotScale
theorem sixtySecondJump : unit sixtyFirstEntry < sixtySecondEntry :=
  Lamps.lower (Nat.le_trans (by decide) sixtyFirstLarge)
end PlotScale

theorem sixtySecondWins : sixtyFirstEntry < sixtySecondEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) sixtyFirstLarge)) PlotScale.sixtySecondJump

end
end TreeColors

/- ColorPrefixOrder.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace PrefixOrder
open Query Machine Scan

abbrev Map := Tape → Tape
def ones (x : Tape) : Rate
  | 0 => 0
  | i+1 => ones x i + (x i).toNat
def move (n : Nat) (b : Box) : Map := fun x i =>
  if ∃ m, Eval b.p b.e n 0 0 m ∧ Eval b.q b.d m (i+1) (ones x i) 0
  then !x i else x i
def fixes (f : Map) (k : Nat) := ∀ x, repeatOp f k x = x
def order (f : Map) (k : Nat) :=
  0 < k ∧ fixes f k ∧ ∀ t, 0 < t → fixes f t → k ≤ t
def candidate (n k) := ∃ b, Size n b ∧ order (move n b) k
def largest (n) := peak (candidate n)
end PrefixOrder

def sixtyThirdEntry := PrefixOrder.largest sixtySecondEntry

namespace PrefixOrder
open Query Machine Scan

def sameBefore (i : Nat) (x y : Tape) := ∀ j, j < i → x j = y j
def rooted (f : Map) :=
  ∀ i x y, sameBefore i x y → (f x i = f y i ↔ x i = y i)

theorem amount {i x y} (h : sameBefore i x y) : ones x i = ones y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ones,ones,h i (by omega),ih (fun j e => h j (by omega))]

theorem normal (n b) : rooted (move n b) := by
  intro i x y h
  unfold move
  rw [amount h]
  split <;> simp

variable {f : Map}

theorem square (h : rooted f) : rooted (f ∘ f) := by
  intro i x y p
  have e : sameBefore i (f x) (f y) :=
    fun j l => (h j x y (fun t u => p t (by omega))).mpr (p j l)
  exact (h i _ _ e).trans (h i _ _ p)

theorem twice (f : Map) (k : Nat) (x) :
    repeatOp f (2*k) x = repeatOp (f ∘ f) k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,repeatOp,repeatOp,ih];rfl

theorem odd {t} (h : rooted f) (a : fixes f (2*t+1)) : fixes f 1 := by
  intro x
  change f x = x
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have s (k) : sameBefore i (repeatOp f k x) x := by
      induction k with
      | zero => exact fun _ _ => rfl
      | succ k u =>
        intro j l
        exact ((h j _ _ (fun r p => u r (by omega))).mpr (u j l)).trans (ih j l)
    have e (k) : repeatOp f (2*k) x i = x i := by
      induction k with
      | zero => rfl
      | succ k u =>
        rw [Nat.mul_succ,repeatOp,repeatOp]
        have z := (h i _ _ (s (2*k))).mpr u
        have p := h i _ _ (s (2*k+1))
        rw [repeatOp,z] at p
        revert p
        cases f (f (repeatOp f (2*k) x)) i <;> cases f x i <;> cases x i <;> simp
    exact (((h i _ _ (s (2*t))).mpr (e t)).symm).trans (congrFun (a x) i)

theorem halves {k} (h : order f (2*k)) : order (f ∘ f) k := by
  refine ⟨by have := h.1;omega,fun x => (twice f k x).symm.trans (h.2.1 x),?_⟩
  intro t p a
  have := h.2.2 _ (show 0 < 2*t by omega) (fun x => (twice f t x).trans (a x))
  omega

theorem power {k} (h : rooted f) (v : order f k) : ∃ j : Nat, k = 2^j := by
  induction k using Nat.strongRecOn generalizing f with
  | ind k ih =>
    have p := v.1
    by_cases a : k = 2*(k/2)
    · obtain ⟨j,e⟩ := ih (k/2) (by omega) (square h) (halves (a ▸ v : order f (2*(k/2))))
      exact ⟨j+1,by rw [Nat.pow_succ,←e];omega⟩
    have z := v.2.1
    rw [show k = 2*(k/2)+1 by omega] at z
    have q := v.2.2 1 (by decide) (odd h z)
    exact ⟨0,by rw [Nat.pow_zero];omega⟩

theorem bounded (n) : ∃ m, ∀ k, candidate n k → k ≤ m := by
  let boxes := (pool n).flatMap (fun p => (pool n).flatMap (fun e =>
    (pool n).flatMap (fun q => (pool n).map (Box.mk p e q))))
  obtain ⟨m,a⟩ := boundOn boxes (fun g => order (move n g)) (by
    intro g j k u v
    exact Nat.le_antisymm (u.2.2 _ v.1 v.2.1) (v.2.2 _ u.1 u.2.1))
  refine ⟨m,?_⟩
  rintro k ⟨b,⟨x,y⟩,z⟩
  exact a b (List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩) k z

end PrefixOrder

end
end TreeColors

/- ColorRotor.lean -/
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

/- ColorEdgeBound.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Boundary

abbrev Family := List Bool → Prop
def cut (b : Bool) (S : Family) : Family := fun w => S (b::w)
def both (S : Family) : Family := fun w => cut false S w ∧ cut true S w
def vol : Nat → Family → Nat
  | 0,S => if S [] then 1 else 0
  | d+1,S => vol d (cut false S) + vol d (cut true S)
def edges : Nat → Family → Nat
  | 0,_ => 0
  | d+1,S => edges d (cut false S) + edges d (cut true S) + 2*vol d (both S)
def survives (m k) := ∃ S, vol (m+m) S = k ∧ 0 < k ∧ m*k ≤ edges (m+m) S
def needed (m) := minimum (survives m)
def cost (n) := needed (Beacons.start n)
end Boundary

def sixtyFourthEntry := Boundary.cost sixtyThirdEntry

namespace Boundary

def estimate (v e : Nat) := v = 0 ∧ e = 0 ∨ ∃ r : Nat, e + 2^r ≤ (r+1)*v

theorem ordered {p q x y a b z : Nat} (l : p ≤ q)
    (u : a + 2^p ≤ (p+1)*x) (v : b + 2^q ≤ (q+1)*y)
    (c : z ≤ x) (d : z ≤ y) :
    ∃ r : Nat, a+b+2*z+2^r ≤ (r+1)*(x+y) := by
  rcases Nat.lt_or_eq_of_le l with g|g
  · by_cases f : p+2 ≤ q
    · refine ⟨q,?_⟩
      have m := Nat.mul_le_mul_right x (Nat.succ_le_succ f)
      change (p+2+1)*x ≤ (q+1)*x at m
      rw [show p+2+1 = (p+1)+2 by omega,Nat.add_mul] at m
      rw [Nat.mul_add]
      rw [Nat.add_right_comm a b, Nat.add_assoc (a+2*z)]
      exact Nat.add_le_add (Nat.le_trans (Nat.add_le_add (Nat.le_of_add_right_le u)
        (Nat.mul_le_mul_left 2 c)) m) v
    obtain rfl : q = p+1 := by omega
    by_cases h : z ≤ 2^p
    · refine ⟨p+1,?_⟩
      rw [Nat.mul_add,Nat.succ_mul (p+1) x]
      omega
    refine ⟨p+1+1,?_⟩
    rw [Nat.pow_succ 2 (p+1),Nat.pow_succ,Nat.succ_mul (p+1+1) (x+y),Nat.mul_add,Nat.succ_mul (p+1) x]
    rw [Nat.pow_succ] at v
    omega
  subst q
  refine ⟨p+1,?_⟩
  rw [Nat.pow_succ,Nat.succ_mul (p+1) (x+y),Nat.mul_add]
  omega

theorem merge {x y a b z} (u : estimate x a) (v : estimate y b)
    (c : z ≤ x) (d : z ≤ y) : estimate (x+y) (a+b+2*z) := by
  rcases u with ⟨rfl,rfl⟩|⟨p,u⟩
  · simpa [Nat.eq_zero_of_le_zero c] using v
  rcases v with ⟨rfl,rfl⟩|⟨q,v⟩
  · simpa [Nat.eq_zero_of_le_zero d] using (show estimate x a from .inr ⟨_,u⟩)
  right
  rcases Nat.le_total p q with h|h
  · exact ordered h u v c d
  rw [Nat.add_comm a b,Nat.add_comm x y]
  exact ordered h v u d c

theorem monotone {S T : Family} (d) (p : ∀ w, S w → T w) : vol d S ≤ vol d T := by
  induction d generalizing S T with
  | zero =>
    by_cases q : S []
    · simp [vol,q,p _ q]
    simp [vol,q]
  | succ d ih =>
    rw [vol,vol]
    exact Nat.add_le_add (ih (fun w => p (false::w))) (ih (fun w => p (true::w)))

theorem boundary (d S) : estimate (vol d S) (edges d S) := by
  induction d generalizing S with
  | zero =>
    by_cases q : S []
    · right; exact ⟨0,by simp [edges,vol,q]⟩
    left; simp [edges,vol,q]
  | succ d ih =>
    rw [vol,edges]
    exact merge (ih _) (ih _) (monotone _ (fun _ h => h.1)) (monotone _ (fun _ h => h.2))

theorem lowerBound {e x m} (a : estimate x e) (h : 0 < x) (q : m*x ≤ e) : 2^m ≤ x := by
  rcases a with ⟨rfl,_⟩|⟨p,a⟩
  · omega
  have b : 0 < 2^p := Nat.pow_pos (by decide)
  have s : m ≤ p := by
    by_cases w : m ≤ p
    · exact w
    have := Nat.mul_le_mul_right x (show p+1 ≤ m by omega)
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le s
  rw [Nat.pow_add, Nat.add_assoc,Nat.add_mul] at a
  have u := Nat.mul_le_mul_right x (show t+1 ≤ 2^t from Nat.lt_two_pow_self)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n:=t))
  rw [Nat.mul_comm x]
  omega

theorem price {m k} (h : survives m k) : 2^m ≤ k := by
  obtain ⟨s,rfl,x,p⟩ := h
  exact lowerBound (boundary _ s) x p

end Boundary

end
end TreeColors

/- ColorSubcube.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Boundary

theorem envelope {x e r : Nat} (u : estimate x e) (a : 2^r ≤ x) (b : x ≤ 2^(r+1)) :
    e + 2^(r+1) ≤ (r+2)*x := by
  rcases u with ⟨rfl,_⟩|⟨p,t⟩
  · have : 0 < 2^r := Nat.pow_pos (by decide)
    omega
  rcases Nat.le_total p (r+1) with l|l
  · have v : ∀ q : Nat, q ≤ r+1 → e + 2^p ≤ (p+1)*x →
        p ≤ q → e + 2^q ≤ (q+1)*x := by
      intro q h a' w
      induction w with
      | refl => exact a'
      | @step j l ih =>
        have g := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show j ≤ r by omega)) a
        specialize ih (by omega)
        rw [Nat.pow_succ,Nat.succ_mul (j+1)]
        omega
    exact v _ (Nat.le_refl _) t l
  have v : ∀ q : Nat, r+1 ≤ q → e + 2^q ≤ (q+1)*x → e + 2^(r+1) ≤ (r+2)*x := by
    intro q w
    induction w with
    | refl => exact fun j => j
    | @step j l ih =>
      intro d
      have y := Nat.le_trans b (Nat.pow_le_pow_right (by decide : 0 < 2) l)
      rw [Nat.pow_succ,Nat.succ_mul (j+1)] at d
      exact ih (by omega)
  exact v _ l t

theorem shaped {x y a b z m : Nat} (u : estimate x a) (v : estimate y b)
    (q : (m+1)*(x+y) ≤ a+b+2*z) (t : x+y = 2^(m+1))
    (l : x ≤ y) (c : z ≤ x) (p : 0 < x) :
    x = 2^m ∧ y = 2^m ∧ z = x ∧ m*x ≤ a := by
  have e := t
  rw [Nat.pow_succ] at e
  have k := envelope v (show 2^m ≤ y by omega) (by omega)
  have r := envelope (r:=m) u
  rw [Nat.succ_mul (m+1),Nat.succ_mul m] at k
  rw [Nat.succ_mul m,Nat.mul_add] at q
  have g : m*x ≤ a := by omega
  have d := lowerBound u p g
  specialize r d (by omega)
  rw [Nat.succ_mul (m+1),Nat.succ_mul m] at r
  omega

inductive Flat : Nat → Nat → Family → Prop
  | point {S : Family} (a : S []) : Flat 0 0 S
  | lock {d m S} (b) (e : vol d (cut (!b) S) = 0)
      (h : Flat d m (cut b S)) : Flat (d+1) m S
  | free {d m S} (b) (e : ∀ w : List Bool, w.length = d → (cut b S w ↔ cut (!b) S w))
      (h : Flat d m (cut b S)) : Flat (d+1) (m+1) S

theorem equal {d S T} (p : ∀ w, S w → T w)
    (e : vol d S = vol d T) (w : List Bool) (l : w.length = d) : S w ↔ T w := by
  subst d
  induction w generalizing S T with
  | nil =>
    by_cases s : S [] <;> by_cases t : T [] <;> simp [vol,s,t] at e ⊢
  | cons b w ih =>
    have a := monotone (S:=cut false S) (T:=cut false T) w.length (fun w => p (false::w))
    have z := monotone (S:=cut true S) (T:=cut true T) w.length (fun w => p (true::w))
    rw [List.length_cons,vol,vol] at e
    exact ih (S:=cut b S) (T:=cut b T) (fun w => p (b::w)) (by cases b <;> omega)

theorem saturated {S d m} (v : vol d S = 2^m) (a : m*vol d S ≤ edges d S) :
    Flat d m S := by
  induction d generalizing S m with
  | zero =>
    have g := Nat.lt_two_pow_self (n:=m)
    by_cases p : S []
    · simp [vol,p] at v
      obtain rfl : m = 0 := by omega
      exact .point p
    simp [vol,p] at v
    omega
  | succ d ih =>
    rw [vol] at v
    rw [vol,edges] at a
    have c := monotone (S:=both S) (T:=cut false S) d (fun _ h => h.1)
    have f := monotone (S:=both S) (T:=cut true S) d (fun _ h => h.2)
    have u := boundary d (cut false S)
    have r := boundary d (cut true S)
    by_cases p : vol d (cut false S) = 0
    · have z : edges d (cut false S) = 0 := by
        rcases u with h|⟨j,h⟩
        · exact h.2
        have g := Nat.lt_two_pow_self (n:=j)
        rw [p,Nat.mul_zero] at h
        omega
      rw [p,Nat.zero_add] at v a
      exact .lock true p (ih v (by omega))
    by_cases t : vol d (cut true S) = 0
    · have z : edges d (cut true S) = 0 := by
        rcases r with h|⟨j,h⟩
        · exact h.2
        have g := Nat.lt_two_pow_self (n:=j)
        rw [t,Nat.mul_zero] at h
        omega
      rw [t,Nat.add_zero] at v a
      exact .lock false t (ih v (by omega))
    have eq (w : List Bool) (l : w.length = d)
        (e : vol d (both S) = vol d (cut false S)) (g : vol d (both S) = vol d (cut true S)) :
        cut false S w ↔ cut true S w :=
      (equal (fun _ h => h.1) e w l).symm.trans (equal (fun _ h => h.2) g w l)
    cases m with
    | zero => rw [Nat.pow_zero] at v;omega
    | succ m =>
      rcases Nat.le_total (vol d (cut false S)) (vol d (cut true S)) with x|x
      · obtain ⟨i,j,w,h⟩ := shaped u r a v x c (by omega)
        exact .free false (fun y l => eq y l w (by omega)) (ih i h)
      rw [Nat.add_comm (vol d (cut false S))] at v a
      rw [Nat.add_comm (edges d (cut false S))] at a
      obtain ⟨i,j,w,h⟩ := shaped r u a v x f (by omega)
      exact .free true (fun y l => (eq y l (by omega) w).symm) (ih i h)

def allBits : Family := fun _ => True
def nothing : Family := fun _ => False
def locked : Nat → Family
  | 0,_ => True
  | _+1,[] => False
  | d+1,b::w => b = false ∧ locked d w

theorem vacant (n) : vol n nothing = 0 ∧ edges n nothing = 0 := by
  induction n with
  | zero => simp [vol,edges,nothing]
  | succ n ih =>
    have g : both nothing = nothing := by funext; simp [both,cut,nothing]
    rw [vol,edges,g]
    change vol n nothing + vol n nothing = _ ∧ edges n nothing + edges n nothing + _ = _
    simp [ih]

theorem whole (n) : vol n allBits = 2^n ∧ edges n allBits = n*2^n := by
  induction n with
  | zero => simp [vol,edges,allBits]
  | succ n ih =>
    have g : both allBits = allBits := by funext; simp [both,cut,allBits]
    rw [vol,edges,g]
    change vol n allBits + vol n allBits = _ ∧
      edges n allBits + edges n allBits + _ = _
    rw [ih.1,ih.2,Nat.pow_succ,Nat.succ_mul n,Nat.mul_assoc n (2^n) 2 |>.symm]
    omega

theorem slice (n d) : vol (n+d) (locked d) = 2^n ∧ edges (n+d) (locked d) = n*2^n := by
  induction d with
  | zero => exact whole n
  | succ d ih =>
    have g : both (locked (d+1)) = nothing := by funext; simp [both,cut,locked,nothing]
    have h : cut false (locked (d+1)) = locked d := by funext; simp [cut,locked]
    have v : cut true (locked (d+1)) = nothing := by funext; simp [cut,locked,nothing]
    rw [← Nat.add_assoc,vol,edges,g,h,v]
    simp [ih,vacant]

theorem sharp (m) : needed m = 2^m := by
  have t := slice m m
  have e : survives m (2^m) := ⟨locked m,t.1,Nat.pow_pos (by decide),Nat.le_of_eq t.2.symm⟩
  have a := minimumSpec (P:=survives m) ⟨_,e⟩
  exact Nat.le_antisymm (a.2 _ e) (price a.1)
end Boundary

theorem sixtyThirdLarge : 256 ≤ sixtyThirdEntry :=
  Nat.le_trans sixtySecondLarge (Nat.le_of_lt sixtyThirdWins)

namespace PlotScale
theorem sixtyFourthJump :
    repeatOp unit (Beacons.chain sixtyThirdEntry) sixtyThirdEntry < sixtyFourthEntry := by
  rw [sixtyFourthEntry,Boundary.cost,Boundary.sharp]
  exact Nat.lt_trans (Beacons.lower sixtyThirdLarge) Nat.lt_two_pow_self
end PlotScale

theorem sixtyFourthWins : sixtyThirdEntry < sixtyFourthEntry := by
  have h := sixtyThirdLarge
  have b : sixtyThirdEntry < Beacons.chain sixtyThirdEntry := Beacons.ahead h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Beacons.chain sixtyThirdEntry))
    PlotScale.sixtyFourthJump

end
end TreeColors

/- ColorSignals.lean -/
namespace TreeColors
noncomputable section
namespace Signals
open Machine Scan

def lamp (O : Rate) (n : Nat) (b : Box) (s : Nat) :=
  ∃ r, Eval b.p b.e n s 0 r ∧ Eval b.q b.d (O r) s n 0
def changes (P : Nat → Prop) (s : Nat) := P s ≠ P (s+1)
def final (P : Nat → Prop) (t : Nat) :=
  ∃ s, t = s+1 ∧ changes P s ∧ ∀ j, s < j → ¬ changes P j
def outputs (O n t) := ∃ b, Size n b ∧ final (lamp O n b) t
def latest (O n) := peak (outputs O n)
def tier : Nat → Rate
  | 0 => id
  | j+1 => latest (tier j)
def time (n : Nat) := tier (n+1) n
end Signals

def sixtyFifthEntry := Signals.time sixtyFourthEntry

namespace Signals
open Machine Scan Expr

theorem unique {P t u} (h : final P t) (g : final P u) : t = u := by
  obtain ⟨i,rfl,p,a⟩ := h
  obtain ⟨j,rfl,q,b⟩ := g
  have := Nat.le_of_not_gt (fun v => a j v q)
  have := Nat.le_of_not_gt (fun v => b i v p)
  omega

theorem bounded (O n) : ∃ m, ∀ k, outputs O n k → k ≤ m := by
  let boxes := (pool n).flatMap (fun p => (pool n).flatMap (fun e =>
    (pool n).flatMap (fun q => (pool n).map (Box.mk p e q))))
  obtain ⟨m,a⟩ := boundOn boxes (fun g => final (lamp O n g))
    (fun _ _ _ u v => unique u v)
  refine ⟨m,?_⟩
  rintro k ⟨b,⟨x,y⟩,z⟩
  exact a b (List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩) k z

theorem attained {O n t} (h : outputs O n t) : Peak (outputs O n) (latest O n) := by
  obtain ⟨_,a⟩ := bounded O n
  exact hasPeak a ⟨_,h⟩

def replace (t : Expr) : Expr → Expr
  | zero => zero
  | x => x
  | y => t
  | z => z
  | inc a => inc (replace t a)
  | dec a => dec (replace t a)
  | mul a b => mul (replace t a) (replace t b)
  | test a b c => test (replace t a) (replace t b) (replace t c)
  | call a b c => call (replace t a) (replace t b) (replace t c)

theorem charge (e) : cost (replace (dec y) e) ≤ 2*cost e := by
  induction e <;> simp only [cost,replace] <;> omega

theorem replaceRun {p t a b c v} (g : Eval p t a b c v) (e r) :
    Eval p (replace t e) a b c r ↔ Eval p e a v c r := by
  induction e generalizing r with
  | zero | x | z =>
    simp only [replace]
    constructor <;> intro u <;> cases u <;> constructor
  | y =>
    constructor
    · intro u
      rw [replace] at u
      rw [Machine.unique u g]
      exact .vy
    intro u
    cases u
    exact g
  | inc e ih =>
    constructor
    · intro u;cases u with | up w => exact .up ((ih _).mp w)
    intro u;cases u with | up w => exact .up ((ih _).mpr w)
  | dec e ih =>
    constructor
    · intro u;cases u with | down w => exact .down ((ih _).mp w)
    intro u;cases u with | down w => exact .down ((ih _).mpr w)
  | mul e f i j =>
    constructor
    · intro u;cases u with | product v w => exact .product ((i _).mp v) ((j _).mp w)
    intro u;cases u with | product v w => exact .product ((i _).mpr v) ((j _).mpr w)
  | test e f g i j k =>
    constructor
    · intro u
      cases u with
      | yes v w => exact .yes ((i _).mp v) ((j _).mp w)
      | no v w => exact .no ((i _).mp v) ((k _).mp w)
    intro u
    cases u with
    | yes v w => exact .yes ((i _).mpr v) ((j _).mpr w)
    | no v w => exact .no ((i _).mpr v) ((k _).mpr w)
  | call e f g i j k =>
    constructor
    · intro u
      cases u with
      | run v w x z => exact .run ((i _).mp v) ((j _).mp w) ((k _).mp x) z
    intro u
    cases u with
    | run v w x z => exact .run ((i _).mpr v) ((j _).mpr w) ((k _).mpr x) z

def later (b : Box) : Box := ⟨b.p,replace (dec y) b.e,b.q,replace (dec y) b.d⟩

theorem waits (p e a s c r) :
    Eval p (replace (dec y) e) a (s+1) c r ↔ Eval p e a s c r :=
  replaceRun (.down (.vy (b:=s+1))) e r

theorem shift (O n b s) : lamp O n (later b) (s+1) = lamp O n b s := by
  apply propext
  simp only [lamp,later,waits]

theorem next {O n b t} (u : final (lamp O n b) t) : final (lamp O n (later b)) (t+1) := by
  obtain ⟨s,rfl,h,g⟩ := u
  refine ⟨s+1,rfl,?_,?_⟩
  · simpa only [changes,shift] using h
  rintro (_|j) l
  · omega
  simpa only [changes,shift] using g j (by omega)

theorem escapes {O n b t} (v : Size (n/2) b) (a : final (lamp O n b) t) :
    t < latest O n := by
  have g : Size n (later b) := by
    obtain ⟨u,w⟩ := v
    have := charge b.e
    have := charge b.d
    simp only [Size,later]
    omega
  have y : outputs O n (t+1) := ⟨_,g,next a⟩
  exact (attained y).2 _ y

theorem freeze (e) : cost (replace zero e) = cost e := by
  induction e <;> simp_all [replace,cost]

end Signals

end
end TreeColors

/- ColorDeadlines.lean -/
namespace TreeColors
noncomputable section
namespace Signals
open Machine Scan Expr PlotScale

theorem stops (k : Nat) : final (fun s => s ≤ k) (k+1) := by
  refine ⟨k,rfl,fun a => Nat.not_succ_le_self k (Eq.mp a (Nat.le_refl k)),?_⟩
  intro j p d
  exact d (propext (by omega))

theorem pulse {p e r n} (s : Eval p e n 0 0 r) (O : Rate) (a : 4 ≤ O r) :
    lamp O n (Beacons.tall p (replace zero e) x) = (fun j => j ≤ Stair.layer 1 (O r)) := by
  funext j
  apply propext
  have h : Eval p (replace zero e) n j 0 r := (replaceRun .lit e r).mpr s
  have q : Eval Bid.proc (Beacons.probe x) (O r) j n (j-Stair.layer 1 (O r)) :=
    .run .lit (.up .vy) (.run .vx .lit .vx (Bid.outer a _)) (Bid.sub _ _)
  constructor
  · rintro ⟨t,u,g⟩
    obtain rfl := Machine.unique u h
    exact Nat.le_of_sub_eq_zero (Machine.unique q g)
  intro l
  rw [Nat.sub_eq_zero_of_le l] at q
  exact ⟨_,h,q⟩

theorem jump {n} (h : 256 ≤ n) (O : Rate) (a : 4 ≤ O (Machine.best n)) :
    Stair.layer 1 (O (Machine.best n)) < latest O n := by
  obtain ⟨p,e,l,s⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have z : outputs O n (Stair.layer 1 (O (Machine.best n))+1) := by
    refine ⟨Beacons.tall p (replace zero e) x,⟨?_,?_⟩,?_⟩
    · simpa only [Beacons.tall,freeze] using l
    · exact Nat.le_trans (by decide +kernel : cost Bid.proc + cost (Beacons.probe x) ≤ 256) h
    rw [pulse s O a]
    exact stops _
  exact (attained z).2 _ z

theorem enough {n} (h : 256 ≤ n) (j) : n ≤ repeatOp Machine.best j n := by
  induction j with
  | zero => exact Nat.le_refl n
  | succ j ih => exact Nat.le_trans ih (Nat.le_of_lt (Beacons.base (Nat.le_trans h ih)))

theorem above {n} (h : 256 ≤ n) (j) : repeatOp Machine.best j n ≤ tier j n := by
  induction j generalizing n with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have b := Beacons.base h
    have z : 256 ≤ Machine.best n := by omega
    have u := ih z
    have g := enough z j
    have v : 4 ≤ tier j (Machine.best n) := by omega
    rw [Vectors.turn]
    exact Nat.le_trans u (Nat.le_of_lt (Nat.lt_trans (Stair.grows _ _ v) (jump h (tier j) v)))

def depth (n) := repeatOp Machine.best (n+1) n

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (depth n) n < time n := by
  have b := Beacons.base h
  have z : 256 ≤ Machine.best n := by omega
  have u := above z n
  have g := enough z n
  have v : 4 ≤ tier n (Machine.best n) := by omega
  have e : depth n = repeatOp Machine.best n (Machine.best n) := Vectors.turn _ _ _
  have k := Stair.mono 1 _ _ (by omega : 4 ≤ depth n) (by rw [e]; exact u)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (iterMono (by omega : 4 ≤ n) (by omega) _) k)
    (jump h (tier n) v)
end Signals

theorem sixtyFourthLarge : 256 ≤ sixtyFourthEntry :=
  Nat.le_trans sixtyThirdLarge (Nat.le_of_lt sixtyFourthWins)

namespace PlotScale
theorem sixtyFifthJump :
    repeatOp unit (Signals.depth sixtyFourthEntry) sixtyFourthEntry < sixtyFifthEntry :=
  Signals.lower sixtyFourthLarge
end PlotScale

theorem sixtyFifthWins : sixtyFourthEntry < sixtyFifthEntry := by
  have h := sixtyFourthLarge
  have b : sixtyFourthEntry ≤ Signals.depth sixtyFourthEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth sixtyFourthEntry))
    PlotScale.sixtyFifthJump

end
end TreeColors

/- ColorFlip.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Pairs

structure Group (A : Type) where
  zero : A
  plus : A → A → A
  neg : A → A
  unit : ∀ a, plus a zero = a
  cancel : ∀ a, plus a (neg a) = zero
  comm : ∀ a b, plus a b = plus b a
  assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  twice : ∀ a b, plus a a = plus b b → a = b
  halves : ∀ a, ∃ b, plus b b = a
  live : ∃ a, a ≠ zero

structure Flip {A} (G : Group A) where
  act : A → A
  invol : ∀ a, act (act a) = a
  linear : ∀ a b, act (G.plus a b) = G.plus (act a) (act b)

def commute {A} {G : Group A} (X Z : Flip G) :=
  ∀ a, X.act (Z.act a) = Z.act (X.act a)

structure System {A} (G : Group A) (d : Nat) where
  x : Fin d → Flip G
  z : Fin d → Flip G
  cross : ∀ i a, (z i).act ((x i).act a) = G.neg ((x i).act ((z i).act a))
  xx : ∀ i j, commute (x i) (x j)
  zz : ∀ i j, commute (z i) (z j)
  zx : ∀ i j, i ≠ j → commute (z i) (x j)

def lists {A : Type} (l : List A) := l.Nodup ∧ ∀ x, x ∈ l
def possible (d m : Nat) := ∃ (A : Type) (G : Group A) (_ : System G d)
    (l : List A), lists l ∧ l.length = m
def least (d) := minimum (possible d)
def amount (n) := least (Signals.time n)
end Pairs

def sixtySixthEntry := Pairs.amount sixtyFifthEntry

namespace Pairs
variable {A : Type} (G : Group A)

theorem left (a b c : A) (h : G.plus a b = G.plus a c) : b = c := by
  have w (x) : G.plus (G.plus a x) (G.neg a) = x := by
    rw [G.comm a x,G.assoc,G.cancel,G.unit]
  exact (w b).symm.trans ((congrArg (fun y => G.plus y (G.neg a)) h).trans (w c))

theorem unique (a b : A) (h : G.plus a b = G.zero) : G.neg a = b :=
  left G a _ _ ((G.cancel a).trans h.symm)

theorem inverse (a) : G.neg (G.neg a) = a := unique G _ _ ((G.comm ..).trans (G.cancel a))

theorem mix (a b c d : A) : G.plus (G.plus a b) (G.plus c d) =
    G.plus (G.plus a c) (G.plus b d) := by
  rw [G.assoc,← G.assoc b,G.comm b c,G.assoc c,G.assoc]

theorem distributes (a b) : G.neg (G.plus a b) = G.plus (G.neg a) (G.neg b) := by
  apply unique
  rw [mix,G.cancel,G.cancel,G.unit]

variable {G} (F : Flip G)
theorem neutral : F.act G.zero = G.zero := by
  apply left G (F.act G.zero)
  rw [← F.linear,G.unit,G.unit]

theorem negates (a) : F.act (G.neg a) = G.neg (F.act a) := by
  symm
  apply unique
  rw [← F.linear,G.cancel,neutral]

theorem noFixed {a} (h : G.neg a = a) : a = G.zero :=
  G.twice _ _ (by have t := G.cancel a;rw [h] at t;rw [G.unit,t])

structure Link {A} (G : Group A) where
  x : Flip G
  z : Flip G
  sign : ∀ a, z.act (x.act a) = G.neg (x.act (z.act a))

namespace Link
variable (p : Link G)

abbrev Fix := {a // p.z.act a = a}

def combine (v : p.Fix × p.Fix) := G.plus v.1.val (p.x.act v.2.val)

theorem cancelFirst (v : p.Fix × p.Fix) :
    G.plus (p.combine v) (p.z.act (p.combine v)) = G.plus v.1.val v.1.val := by
  rw [combine,p.z.linear,p.sign,v.1.property,v.2.property,mix,G.cancel,G.unit]

theorem inject (v w : p.Fix × p.Fix) (h : p.combine v = p.combine w) : v = w := by
  have a : v.1.val = w.1.val :=
    G.twice _ _ (by rw [← p.cancelFirst,← p.cancelFirst,h])
  unfold combine at h
  rw [a] at h
  have b := congrArg p.x.act (left G _ _ _ h)
  rw [p.x.invol,p.x.invol] at b
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)

theorem onto (a : A) : ∃ v, p.combine v = a := by
  obtain ⟨b,rfl⟩ := G.halves a
  have h : p.z.act (G.plus b (p.z.act b)) = G.plus b (p.z.act b) := by
    rw [p.z.linear,p.z.invol,G.comm]
  let c := G.plus b (G.neg (p.z.act b))
  have q : p.z.act c = G.neg c := by
    unfold c
    rw [p.z.linear,negates,p.z.invol,distributes,inverse,G.comm]
  have w : p.z.act (p.x.act c) = p.x.act c := by
    rw [p.sign,q,negates,inverse]
  refine ⟨(⟨_,h⟩,⟨_,w⟩),?_⟩
  change G.plus (G.plus b (p.z.act b)) (p.x.act (p.x.act c)) = _
  rw [p.x.invol]
  unfold c
  rw [mix,G.cancel,G.unit]

def fixed : Group p.Fix where
  zero := ⟨_,neutral p.z⟩
  plus a b := ⟨G.plus a.val b.val,by rw [p.z.linear,a.property,b.property]⟩
  neg a := ⟨G.neg a.val,by rw [negates,a.property]⟩
  unit a := Subtype.ext (G.unit a.val)
  cancel a := Subtype.ext (G.cancel a.val)
  comm a b := Subtype.ext (G.comm a.val b.val)
  assoc a b c := Subtype.ext (G.assoc a.val b.val c.val)
  twice a b e := Subtype.ext (G.twice _ _ (congrArg Subtype.val e))
  halves a := by
    obtain ⟨b,e⟩ := G.halves a.val
    have t := G.twice (p.z.act b) b (by rw [← p.z.linear,e,a.property])
    exact ⟨⟨b,t⟩,Subtype.ext e⟩
  live := by
    obtain ⟨a,h⟩ := G.live
    obtain ⟨v,rfl⟩ := p.onto a
    by_cases d : v.1.val = G.zero
    · refine ⟨v.2,fun e => h ?_⟩
      have f : v.2.val = G.zero := congrArg Subtype.val e
      rw [combine,d,f,neutral,G.unit]
    exact ⟨v.1,fun e => d (congrArg Subtype.val e)⟩

def restrict (T : Flip G) (h : commute p.z T) : Flip p.fixed where
  act a := ⟨T.act a.val,by rw [h,a.property]⟩
  invol a := Subtype.ext (T.invol a.val)
  linear a b := Subtype.ext (T.linear a.val b.val)
end Link

variable {d : Nat} (S : System G (d+1))
def pair := Link.mk (S.x 0) (S.z 0) (S.cross 0)

def remaining : System (pair S).fixed d where
  x i := (pair S).restrict (S.x i.succ) (S.zx 0 i.succ (Ne.symm (Fin.succ_ne_zero i)))
  z i := (pair S).restrict (S.z i.succ) (S.zz 0 i.succ)
  cross i a := Subtype.ext (S.cross i.succ a.val)
  xx i j a := Subtype.ext (S.xx i.succ j.succ a.val)
  zz i j a := Subtype.ext (S.zz i.succ j.succ a.val)
  zx i j h a := Subtype.ext (S.zx i.succ j.succ (by simpa using h) a.val)

end Pairs

end
end TreeColors

/- ColorPairSizes.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Pairs
variable {A : Type} {G : Group A} {d : Nat}

def square (l : List A) := l.flatMap fun a => l.map (Prod.mk a)

theorem volume (l : List A) : (square l).length = l.length*l.length := by
  have u (r : List A) :
      (r.flatMap fun a => l.map (Prod.mk a)).length = r.length*l.length := by
    induction r with
    | nil => simp
    | cons a r ih => simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_cons,ih,Nat.succ_mul,Nat.add_comm]
  exact u _

theorem complete {l : List A} (h : lists l) : lists (square l) := by
  have u (r : List A) (a : r.Nodup) : (r.flatMap fun i => l.map (Prod.mk i)).Nodup := by
    induction r with
    | nil => exact .nil
    | cons x r ih =>
      obtain ⟨p,g⟩ := List.nodup_cons.mp a
      refine List.nodup_append.mpr ⟨Abelian.uniqueMap _ _ (fun _ _ e => congrArg Prod.snd e)
        h.1,ih g,?_⟩
      intro v b w c e
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      obtain ⟨i,z,y⟩ := List.mem_flatMap.mp c
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp y
      exact p ((Prod.mk.inj e).1.symm ▸ z)
  exact ⟨u _ h.1,fun v => List.mem_flatMap.mpr
    ⟨_,h.2 v.1,List.mem_map.mpr ⟨_,h.2 v.2,rfl⟩⟩⟩

theorem restrictList {l : List A} (h : lists l) (p : A → Prop) :
    ∃ r : List {x // p x}, lists r := by
  let q := l.filter (fun a => decide (p a))
  have w (a) : a ∈ q ↔ p a := by simp [q,h.2]
  let u := fun a => (w a).mp
  let r := q.attachWith p u
  have v : (r.map Subtype.val).Nodup := by
    have e : r.map Subtype.val = q := by simp [r]
    rw [e]
    exact h.1.sublist (List.filter_sublist)
  refine ⟨r,?_,fun x => (List.mem_attachWith u x).mpr ((w _).mpr x.property)⟩
  exact (List.pairwise_map.mp v).imp (fun a e => a (congrArg Subtype.val e))

theorem factor {l : List A} (h : lists l) (p : Link G) :
    ∃ r : List p.Fix, lists r ∧ l.length = r.length*r.length := by
  obtain ⟨r,u⟩ := restrictList h (fun x => p.z.act x = x)
  have w := complete u
  have d := Abelian.uniqueMap _ _ p.inject w.1
  have a := d.length_le_of_subset (l₂:=l) (fun _ _ => h.2 _)
  have b : l ⊆ (square r).map p.combine := by
    intro x _
    obtain ⟨v,rfl⟩ := p.onto x
    exact List.mem_map.mpr ⟨v,w.2 _,rfl⟩
  have c := Nat.le_antisymm (h.1.length_le_of_subset b) a
  exact ⟨_,u,by simpa [volume] using c⟩

theorem floor {l : List A} (h : lists l) (g : Group A) : 3 ≤ l.length := by
  obtain ⟨a,e⟩ := g.live
  have u : g.neg a ≠ g.zero := by
    intro v
    have w := g.cancel a
    rw [v,g.unit] at w
    exact e w
  have w : g.neg a ≠ a := fun q => e (noFixed q)
  have v : [g.neg a,a,g.zero].Nodup := by simp [e,u,w]
  exact v.length_le_of_subset (fun _ _ => h.2 _)

theorem forced {m} (h : possible d m) : ∃ q : Nat, 3 ≤ q ∧ m = q^(2^d) := by
  induction d generalizing m with
  | zero =>
    obtain ⟨A,G,_,l,t,rfl⟩ := h
    exact ⟨_,floor t G,by simp⟩
  | succ d ih =>
    obtain ⟨A,G,S,l,t,rfl⟩ := h
    obtain ⟨r,u,w⟩ := factor t (pair S)
    obtain ⟨q,a,b⟩ := ih (m:=r.length) ⟨_,_,remaining S,r,u,rfl⟩
    exact ⟨q,a,by rw [w,b,Nat.pow_succ,Nat.pow_mul,Nat.pow_two]⟩

def double (G : Group A) : Group (A × A) where
  zero := (G.zero,G.zero)
  plus a b := (G.plus a.1 b.1,G.plus a.2 b.2)
  neg a := (G.neg a.1,G.neg a.2)
  unit a := Prod.ext (G.unit _) (G.unit _)
  cancel a := Prod.ext (G.cancel _) (G.cancel _)
  comm a b := Prod.ext (G.comm ..) (G.comm ..)
  assoc a b c := Prod.ext (G.assoc ..) (G.assoc ..)
  twice a b e := Prod.ext (G.twice _ _ (Prod.mk.inj e).1) (G.twice _ _ (Prod.mk.inj e).2)
  halves a := by
    obtain ⟨x,u⟩ := G.halves a.1
    obtain ⟨y,v⟩ := G.halves a.2
    exact ⟨(x,y),Prod.ext u v⟩
  live := by
    obtain ⟨x,h⟩ := G.live
    exact ⟨(x,x),fun e => h (Prod.mk.inj e).1⟩

def swap (G : Group A) : Flip (double G) :=
  ⟨fun a => (a.2,a.1),fun _ => rfl,fun _ _ => rfl⟩

def sign (G : Group A) : Flip (double G) :=
  ⟨fun a => (a.1,G.neg a.2),fun _ => Prod.ext rfl (inverse G _),
    fun _ _ => Prod.ext rfl (distributes G ..)⟩

def lift (F : Flip G) : Flip (double G) :=
  ⟨fun a => (F.act a.1,F.act a.2),fun _ => Prod.ext (F.invol _) (F.invol _),
    fun _ _ => Prod.ext (F.linear ..) (F.linear ..)⟩

theorem together {f g : Flip G} (h : commute f g) : commute (lift f) (lift g) :=
  fun a => Prod.ext (h a.1) (h a.2)

def grow (S : System G d) : System (double G) (d+1) where
  x := Fin.cases (swap G) (fun i => lift (S.x i))
  z := Fin.cases (sign G) (fun i => lift (S.z i))
  cross i a := by
    induction i using Fin.cases with
    | zero => exact Prod.ext (inverse G a.2).symm rfl
    | succ i => exact Prod.ext (S.cross i a.1) (S.cross i a.2)
  xx i j := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => rfl
    · exact fun _ => rfl
    · exact fun _ => rfl
    exact together (S.xx _ _)
  zz i j := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => rfl
    · exact fun _ => Prod.ext rfl (negates _ _).symm
    · exact fun _ => Prod.ext rfl (negates _ _)
    exact together (S.zz _ _)
  zx i j h := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact False.elim (h rfl)
    · exact fun _ => Prod.ext rfl (negates _ _).symm
    · exact fun _ => rfl
    exact together (S.zx _ _ (by simpa using h))

def trit : Group (Fin 3) where
  zero := 0
  plus a b := a+b
  neg a := -a
  unit := by decide
  cancel := by decide
  comm := by decide
  assoc := by decide
  twice := by decide
  halves := by decide
  live := by decide

def base : System trit 0 where
  x := Fin.elim0
  z := Fin.elim0
  cross i := Fin.elim0 i
  xx i := Fin.elim0 i
  zz i := Fin.elim0 i
  zx i := Fin.elim0 i

theorem construct (d) : possible d (3^(2^d)) := by
  induction d with
  | zero => exact ⟨_,_,base,[0,1,2],⟨by decide,by decide⟩,rfl⟩
  | succ d ih =>
    obtain ⟨A,G,S,l,t,b⟩ := ih
    exact ⟨_,_,grow S,square l,complete t,by rw [volume,b,Nat.pow_succ,Nat.pow_mul,Nat.pow_two]⟩

theorem sharp (d) : least d = 3^(2^d) := by
  obtain ⟨a,b⟩ := minimumSpec (P:=possible d) ⟨_,construct d⟩
  obtain ⟨q,h,e⟩ := forced a
  exact Nat.le_antisymm (b _ (construct d)) (Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.le_of_eq e.symm))

theorem far (d) : d < least d := by
  rw [sharp]
  exact Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide) _))
end Pairs

theorem sixtyFifthLarge : 256 ≤ sixtyFifthEntry :=
  Nat.le_trans sixtyFourthLarge (Nat.le_of_lt sixtyFifthWins)

namespace PlotScale
theorem sixtySixthJump :
    repeatOp unit (Signals.depth sixtyFifthEntry) sixtyFifthEntry < sixtySixthEntry :=
  Nat.lt_trans (Signals.lower sixtyFifthLarge) (Pairs.far _)
end PlotScale

theorem sixtySixthWins : sixtyFifthEntry < sixtySixthEntry := by
  have h := sixtyFifthLarge
  have b : sixtyFifthEntry ≤ Signals.depth sixtyFifthEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth sixtyFifthEntry))
    PlotScale.sixtySixthJump

end
end TreeColors

/- ColorPosition.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Positions
open Blocks

abbrev Word := List Nat
abbrev Mask := Nat → Prop
def same (k : Nat) (I : Mask) (w v : Word) :=
  ∀ j, j < k → I j → w[j]? = v[j]?
def part (k) (l w : Word) := w.Sublist l ∧ w.length = k
def canonical {A : Type} (k) (I) (C : Word → A) (l) :=
  ∀ w v, part k l w → part k l v → (C w = C v ↔ same k I w v)
def long (n k : Nat) (l : Word) := ∃ a ∈ l, n+a+k+1 ≤ l.length
def found (n k N) (C : Ramsey.Paint) :=
  ∃ l : Word, l.Pairwise (· > ·) ∧ (∀ a ∈ l, a < N) ∧ long n k l ∧
    ∃ I, canonical k I C l
def avoids (n k N) := ∃ C, ¬found n k N C
def endPoint (n k) := peak (avoids n k)

end Positions

def sixtySeventhEntry := Positions.endPoint sixtySixthEntry sixtySixthEntry

namespace Positions
open Blocks
variable {A : Type} {U : Collection}

def sig (U : Collection) (f : Nat → A) := fun g : Nat → A => U (fun t => f t = g t)
def row (C : Word → A) (w : Word) := fun t => C (t::w)
def steady (U : Collection) (C : Word → A) (w) := ∃ y, U (fun t => row C w t = y)
def majority (U : Collection) (P : Word → Prop) (w : Word) := U (fun t => P (t::w))
def vote (U : Collection) : Nat → (Word → Prop) → Prop
  | 0,P => P []
  | k+1,P => vote U k (majority U P)
def extendMask (p : Prop) (I : Mask) : Mask
  | 0 => p
  | i+1 => I i

theorem heads {k I p a b w v} :
    same (k+1) (extendMask p I) (a::w) (b::v) ↔ (p → a=b) ∧ same k I w v := by
  constructor
  · intro h
    exact ⟨fun t => Option.some.inj (h 0 (by omega) t),fun j l q =>
      h (j+1) (by omega) q⟩
  rintro ⟨h,g⟩ (_|j) t u
  · exact congrArg some (h u)
  exact g j (by omega) u

theorem symmetric {k I w v} (h : same k I w v) : same k I v w :=
  fun j l p => (h j l p).symm

theorem signature (u : Ultra U) (f g : Nat → A) :
    sig U f = sig U g ↔ U (fun t => f t = g t) := by
  constructor
  · intro e
    change sig U f g
    rw [e]
    exact u.all (fun _ => rfl)
  intro e
  funext h
  exact propext ⟨fun w => u.up (u.meet e w) (fun _ l => l.1.symm.trans l.2),
    fun w => u.up (u.meet e w) (fun _ l => l.1.trans l.2)⟩

theorem correct (u : Ultra U) (P : SetN) : U (fun t => P t ↔ U P) := by
  by_cases h : U P
  · exact u.up h (fun _ a => ⟨fun _ => h,fun _ => a⟩)
  exact u.up (u.compl h) (fun _ a => iff_of_false a h)

theorem allOf {B : Type} (u : Ultra U) (l : List B) (P : B → SetN)
    (h : ∀ b ∈ l, U (P b)) : U (fun t => ∀ b ∈ l, P b t) := by
  induction l with
  | nil => exact u.all (by simp)
  | cons b l ih =>
    have a := ih (fun w e => h w (List.mem_cons_of_mem _ e))
    exact u.up (u.meet (h b List.mem_cons_self) a) (by simp [Maximal.Sub,both])

def subs : Word → List Word
  | [] => [[]]
  | a::l => subs l ++ (subs l).map (List.cons a)

theorem listed {w l} (h : List.Sublist w l) : w ∈ subs l := by
  induction h with
  | slnil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons_cons _ _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem faces (u : Ultra U) {k l} (P : Word → SetN) (a : ∀ w, U (P w)) :
    U (fun t => ∀ w, part k l w → P w t) :=
  u.up (allOf u (subs l) P (fun w _ => a w)) (fun _ e _ p => e _ (listed p.1))

def limit (U : Collection) (C : Word → A) := fun w => sig U (row C w)
abbrev Tests := List (Word → Prop)
def lift (U : Collection) (C : Word → A) (L : Tests) :=
  steady U C :: L.map (majority U)
def picked (U : Collection) (C : Word → A) (k : Nat) (I) :=
  extendMask (¬ vote U k (steady U C)) I

def agrees (U : Collection) (k) (L : Tests) (l) :=
  ∀ w, part k l w → ∀ P ∈ L, P w ↔ vote U k P

def realized (U : Collection) (C : Word → A) (w : Word) (t : Nat) :=
  steady U C w → U (fun s => row C w s = C (t::w))
def stored (U : Collection) (k) (C : Word → A) (l) :=
  ∀ t w, part k l (t::w) → realized U C w t

structure Ready (U : Collection) (k) (I) (C : Word → A) (L l) : Prop where
  colors : canonical k I C l
  flags : agrees U k L l
  kept : stored U k C l

structure Offer (U : Collection) (k) (C : Word → A) (L : Tests) (l : Word) (t : Nat) : Prop where
  fresh : ∀ b ∈ l, t > b
  actual : ∀ w, part k l w → realized U C w t
  flags : ∀ w, part k l w → ∀ P ∈ L, P (t::w) ↔ majority U P w
  sync : ∀ w v, part k l w → part k l v →
    (C (t::w) = C (t::v) ↔ limit U C w = limit U C v)
  old : ∀ w v, part k l w → part (k+1) l v →
    (C (t::w) = C v ↔ U (fun j => C (j::w) = C v))

theorem often (u : Ultra U) (k) (C : Word → A) (L l) : U (Offer U k C L l) := by
  have a := allOf u l (fun b t => t > b) (fun b _ => u.tail (b+1))
  have b : U (fun t => ∀ w, part k l w → realized U C w t) := by
    apply faces u
    intro w
    by_cases h : steady U C w
    · obtain ⟨x,r⟩ := h
      exact u.up r (fun t p _ => by change row C w t = x at p;unfold row at p;rw [p];exact r)
    exact u.all (fun _ p => False.elim (h p))
  have c : U (fun t => ∀ w, part k l w → ∀ P ∈ L, P (t::w) ↔ majority U P w) := by
    apply faces u
    intro w
    apply allOf u L
    exact fun P _ => correct u (fun t => P (t::w))
  have d : U (fun t => ∀ w, part k l w → ∀ v, part k l v →
      (C (t::w) = C (t::v) ↔ limit U C w = limit U C v)) := by
    apply faces u
    intro w
    apply faces u
    intro v
    simp only [limit,signature u]
    exact correct u _
  have e : U (fun t => ∀ w, part k l w → ∀ v, part (k+1) l v →
      (C (t::w) = C v ↔ U (fun j => C (j::w) = C v))) := by
    apply faces u
    intro w
    apply faces u
    intro v
    exact correct u _
  apply u.up (u.meet a (u.meet b (u.meet c (u.meet d e))))
  rintro _ ⟨i,j,m,p,q⟩
  exact ⟨i,j,m,fun w v s => p w s v,fun w v s => q w s v⟩

end Positions

end
end TreeColors

/- ColorErdos.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Positions
open Blocks

variable {A : Type} {U : Collection} {k : Nat} {I : Mask} {C : Word → A}
    {L : Tests} {l w v : Word} {t b : Nat}

theorem either (h : part (k+1) (t::l) w) :
    part (k+1) l w ∨ ∃ v, w = t::v ∧ part k l v := by
  obtain ⟨g,f⟩ := h
  rcases List.sublist_cons_iff.mp g with q|⟨v,rfl,r⟩
  · exact .inl ⟨q,f⟩
  exact .inr ⟨v,rfl,r,Nat.succ.inj f⟩

theorem down (h : part (k+1) l (b::v)) : part k l v :=
  ⟨(List.tail_sublist _).trans h.1,Nat.succ.inj h.2⟩

theorem compare (u : Ultra U) (q : Ready U k I (limit U C) (lift U C L) l)
    (g : Ready U (k+1) (picked U C k I) C L l) (a : Offer U k C L l t)
    (f : part k l w) (e : part (k+1) l (b::v)) :
    C (t::w) = C (b::v) ↔ same (k+1) (picked U C k I) (t::w) (b::v) := by
  have j := down e
  have ne := Nat.ne_of_gt (a.fresh b (e.1.subset List.mem_cons_self))
  have r := q.flags v j _ List.mem_cons_self
  have p := q.flags w f _ List.mem_cons_self
  rw [a.old _ _ f e,picked,heads,← q.colors w v f j,limit,limit,signature u]
  constructor
  · intro m
    have d := p.mp ⟨C (b::v),m⟩
    have z := g.kept b v e (r.mpr d)
    exact ⟨fun n => False.elim (n d),u.up (u.meet m z) (fun _ h => h.1.trans h.2.symm)⟩
  rintro ⟨h,z⟩
  have d : vote U k (steady U C) := by
    apply Classical.byContradiction
    exact fun n => ne (h n)
  have m := g.kept b v e (r.mpr d)
  exact u.up (u.meet z m) (fun _ h => h.1.trans h.2)

theorem append (u : Ultra U) (q : Ready U k I (limit U C) (lift U C L) l)
    (g : Ready U (k+1) (picked U C k I) C L l) (a : Offer U k C L l t) :
    Ready U (k+1) (picked U C k I) C L (t::l) := by
  have mix (w v) (f : part k l w) (e : part (k+1) l v) :
      C (t::w) = C v ↔ same (k+1) (picked U C k I) (t::w) v := by
    cases v with
    | nil => have := e.2; simp at this
    | cons b v => exact compare u q g a f e
  constructor
  · intro w v f e
    rcases either f with p|⟨w,rfl,r⟩ <;> rcases either e with h|⟨v,rfl,s⟩
    · exact g.colors w v p h
    · exact ⟨fun b => symmetric ((mix _ _ s p).mp b.symm),
        fun b => ((mix _ _ s p).mpr (symmetric b)).symm⟩
    · exact mix _ _ r h
    rw [a.sync _ _ r s,q.colors w v r s,picked,heads]
    simp
  · intro w f P e
    rcases either f with p|⟨w,rfl,r⟩
    · exact g.flags w p P e
    exact (a.flags w r P e).trans
      (q.flags w r _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,e,rfl⟩)))
  intro b w e
  rcases either e with p|⟨v,d,s⟩
  · exact g.kept b w p
  cases d
  exact a.actual _ s

def Tree (U : Collection) (G : Word → Prop) :=
  G [] ∧ ∀ l, G l → U (fun t => G (t::l) ∧ ∀ b ∈ l, t > b)

theorem erdosRado (u : Ultra U) (k) (C : Word → A) (L) :
    ∃ I G, Tree U G ∧ ∀ l, G l → Ready U k I C L l := by
  induction k generalizing A L with
  | zero =>
    refine ⟨fun _ => False,fun _ => True,⟨trivial,?_⟩,?_⟩
    · intro l _
      exact u.up (allOf u l (fun b t => t>b) (fun b _ => u.tail (b+1)))
        (fun _ a => ⟨trivial,a⟩)
    intro l _
    constructor
    · intro w v f e
      obtain rfl := List.eq_nil_of_length_eq_zero f.2
      obtain rfl := List.eq_nil_of_length_eq_zero e.2
      exact ⟨fun _ _ _ _ => rfl,fun _ => rfl⟩
    · intro w h P _
      obtain rfl := List.eq_nil_of_length_eq_zero h.2
      exact Iff.rfl
    intro t w h
    have := h.2
    simp at this
  | succ k ih =>
    obtain ⟨I,G,g,p⟩ := ih (limit U C) (lift U C L)
    let J := picked U C k I
    refine ⟨J,fun l => G l ∧ Ready U (k+1) J C L l,⟨⟨g.1,?_⟩,?_⟩,fun _ e => e.2⟩
    · have q (w) (a : part (k+1) [] w) : False := by
        have d := a.1.length_le
        rw [a.2,List.length_nil] at d
        omega
      exact ⟨fun _ _ h => False.elim (q _ h),fun _ h => False.elim (q _ h),
        fun _ _ h => False.elim (q _ h)⟩
    intro l a
    apply u.up (u.meet (g.2 l a.1) (often u k C L l))
    exact fun _ e => ⟨⟨e.1.1,append u (p _ a.1) a.2 e.2⟩,e.1.2⟩

theorem longEnough {G} (u : Ultra U) (g : Tree U G) (n k) :
    ∃ l, G l ∧ List.Pairwise (· > ·) l ∧ long n k l := by
  obtain ⟨a,_,e,_⟩ := u.wide _ (g.2 [] g.1) 0
  have b (j : Nat) : ∃ l, G l ∧ List.Pairwise (· > ·) l ∧ a ∈ l ∧ j+1 = l.length := by
    induction j with
    | zero => exact ⟨[a],e,by simp,List.mem_cons_self,rfl⟩
    | succ j ih =>
      obtain ⟨l,h,p,q,s⟩ := ih
      obtain ⟨t,_,x,y⟩ := u.wide _ (g.2 l h) 0
      exact ⟨t::l,x,List.pairwise_cons.mpr ⟨y,p⟩,List.mem_cons_of_mem _ q,congrArg Nat.succ s⟩
  obtain ⟨l,h,p,q,s⟩ := b (n+a+k)
  exact ⟨l,h,p,a,q,Nat.le_of_eq s⟩

theorem transfer (u : Ultra U) (w : Word) (C : Nat → Ramsey.Paint) :
    U (fun t => ∀ x ∈ subs w, ∀ y ∈ subs w,
      (C t x = C t y ↔ sig U (fun i => C i x) = sig U (fun i => C i y))) := by
  apply allOf u (subs w)
  intro x _
  apply allOf u (subs w)
  intro y _
  rw [signature u]
  exact correct u (fun t => C t x = C t y)

theorem exactRun (n k : Nat) : Peak (avoids n k) (endPoint n k) := by
  obtain ⟨U,u,_⟩ := Blocks.idempotent
  have stop : ¬∀ t, ∃ N ≥ t, avoids n k N := by
    intro g
    let C : Nat → Ramsey.Paint := fun j => choose (choose_spec (g j)).2
    obtain ⟨I,G,p,z⟩ := erdosRado u k (fun x => sig U (fun j => C j x)) []
    obtain ⟨l,a,h,b⟩ := longEnough u p n k
    have cover := allOf u l (fun x i => x < i) (fun x _ => u.tail (x+1))
    obtain ⟨t,_,v,q⟩ := u.wide _ (u.meet cover (transfer u l C)) 0
    apply choose_spec (choose_spec (g t)).2
    refine ⟨l,h,fun x e => Nat.lt_of_lt_of_le (v x e) (choose_spec (g t)).1,b,I,?_⟩
    intro x y r s
    exact (q x (listed r.1) y (listed s.1)).trans ((z _ a).colors x y r s)
  obtain ⟨b,e⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=b)
  · exact fun v h => Nat.le_of_not_ge (fun p => e ⟨_,p,h⟩)
  exact ⟨0,fun _ => 0,fun ⟨_,_,h,⟨a,e,_⟩,_⟩ => Nat.not_lt_zero _ (h a e)⟩

end Positions

end
end TreeColors

/- ColorWindows.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Positions

def window (w : Word) (k i : Nat) := ((w.drop i).take k).reverse

variable {w : Word} {n k i j : Nat}

theorem len (h : i+k ≤ w.length) : ((w.drop i).take k).length = k := by
  simp only [List.length_take,List.length_drop]
  exact Nat.min_eq_left (by omega)

theorem selected (h : i+k ≤ w.length) : part k w.reverse (window w k i) :=
  ⟨((List.take_sublist _ _).trans (List.drop_sublist _ _)).reverse,
    List.length_reverse.trans (len h)⟩

theorem atPos (h : i+k ≤ w.length) (g : j < k) :
    (window w k i)[j]? = some (w[i+(k-1-j)]' (by omega)) := by
  have p : j < (window w k i).length := by rw [(selected h).2]; exact g
  unfold window at p ⊢
  rw [List.getElem?_eq_getElem p,List.getElem_reverse,List.getElem_take,List.getElem_drop]
  congr 2
  rw [len h]

theorem asc (p : w.Pairwise (· < ·)) {a b : Nat} (h : a < b) (t : b < w.length) :
    w[a] < w[b] := List.pairwise_iff_getElem.mp p _ _ (by omega) t h

theorem plain {C : Ramsey.Paint} {I}
    (p : w.Pairwise (· < ·)) (b : ∀ v, C v < n) (l : n+k ≤ w.length)
    (r : canonical k I C w.reverse) :
    ∀ j, j < k → ¬ I j := by
  intro t g h
  let f i := C (window w k i)
  have d : ((List.range (n+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j a e v
    have m := List.mem_range.mp e
    have x : i+k ≤ w.length := by omega
    have y : j+k ≤ w.length := by omega
    intro eq
    have u := (r _ _ (selected x) (selected y)).mp eq t g h
    rw [atPos x g,atPos y g] at u
    exact Nat.ne_of_lt (asc p (Nat.add_lt_add_right v (k-1-t)) (by omega)) (Option.some.inj u)
  have a : (List.range (n+1)).map f ⊆ List.range n := by
    intro x u
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    exact List.mem_range.mpr (b _)
  have z := d.length_le_of_subset a
  simp at z
  omega

def read (w : Word) : Rate := fun j => w.getD j 0
theorem gets (e : i < w.length) : read w i = w[i] := by
  rw [read,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];rfl

theorem views (h : i+k ≤ w.length) (p : 2 ≤ k) :
    read (window w k i) (k-1) = read w i ∧
    read (window w k i) (k-2) = read w (i+1) := by
  have a := atPos h (show k-1 < k by omega)
  have b := atPos h (show k-2 < k by omega)
  simp only [read,List.getD_eq_getElem?_getD,a,b,Nat.sub_self,Nat.add_zero,
    show k-1-(k-2) = 1 by omega,
    List.getElem?_eq_getElem (show i < w.length by omega),
    List.getElem?_eq_getElem (show i+1 < w.length by omega),Option.getD_some,true_and]

theorem hard {n k} (h : 4 ≤ n) (p : 2 ≤ k) : Vectors.run n n ≤ endPoint n k := by
  obtain ⟨x,b,q⟩ := (Vectors.exactRun n n).1
  let N := Vectors.run n n
  have mark (i j : Nat) : ∃ a : Fin n, i < j → j < N → x j a < x i a := by
    by_cases v : i < j ∧ j < N
    · obtain ⟨a,e⟩ := Classical.not_forall.mp (q _ _ v.1 v.2)
      exact ⟨a,fun _ _ => Nat.lt_of_not_ge e⟩
    exact ⟨⟨0,by omega⟩,fun r s => False.elim (v ⟨r,s⟩)⟩
  let m := fun i j => choose (mark i j)
  let C : Ramsey.Paint := fun w => (m (read w (k-1)) (read w (k-2))).val
  apply (exactRun n k).2
  refine ⟨C,?_⟩
  rintro ⟨l,r,u,⟨a,e,t⟩,I,g⟩
  let v := l.reverse
  have z : v.reverse = l := List.reverse_reverse _
  have y : v.Pairwise (· < ·) := List.pairwise_reverse.mpr r
  rw [← z,List.length_reverse] at t
  rw [← z] at g
  have free := plain y (C:=C) (n:=n) (fun _ => Fin.isLt _) (by omega) g
  have small (i) (s : i < v.length) : read v i < N := by
    rw [gets s]
    exact u _ (List.mem_reverse.mp (List.getElem_mem s))
  have d (i j) (g : i < j) (r : j < v.length) : read v i < read v j := by
    rw [gets (by omega : i < v.length),gets r]
    exact asc y g r
  have low : read v 0 ≤ a := by
    have ev : a ∈ v := List.mem_reverse.mpr e
    obtain ⟨i,l,w⟩ := List.mem_iff_getElem.mp ev
    rw [← w,← gets l]
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.le_of_lt (d _ _ (by omega) l)
  have view (i) (e : i+k ≤ v.length) :
      C (window v k i) = (m (read v i) (read v (i+1))).val := by
    unfold C
    rw [(views e p).1,(views e p).2]
  let c := m (read v 0) (read v 1)
  have falls (i) (s : i < n+a+1) : x (read v (i+1)) c < x (read v i) c := by
    have s0 : 0+k ≤ v.length := by omega
    have si : i+k ≤ v.length := by omega
    have eq := (g _ _ (selected s0) (selected si)).mpr (fun j f t => False.elim (free j f t))
    rw [view _ s0,view _ si] at eq
    have r : c = m (read v i) (read v (i+1)) := Fin.ext eq
    rw [r]
    exact choose_spec (mark _ _) (d _ _ (by omega) (by omega)) (small _ (by omega))
  have bound := b _ (small 0 (by omega)) c
  have no := Ramsey.strictlyDown (x:=fun i => x (read v i) c) falls
  omega

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < endPoint n n :=
  Nat.lt_of_lt_of_le (Vectors.above _ h) (hard h (by omega))
end Positions

theorem sixtySixthLarge : 256 ≤ sixtySixthEntry :=
  Nat.le_trans sixtyFifthLarge (Nat.le_of_lt sixtySixthWins)

namespace PlotScale
theorem sixtySeventhJump : unit sixtySixthEntry < sixtySeventhEntry :=
  Positions.lower (Nat.le_trans (by decide) sixtySixthLarge)
end PlotScale

theorem sixtySeventhWins : sixtySixthEntry < sixtySeventhEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) sixtySixthLarge)) PlotScale.sixtySeventhJump

end
end TreeColors

/- ColorUnitSum.lean -/
namespace TreeColors
open Classical
noncomputable section
namespace Reciprocals

def total (f : Rate) : Rate
  | 0 => 0
  | k+1 => total f k + f k

def fits (k Q : Nat) (x X : Rate) :=
  0 < Q ∧ (∀ i, i < k → x i*X i = Q) ∧
  (∀ i j, i ≤ j → j < k → x i ≤ x j) ∧ total X k < Q
def close (k m : Nat) :=
  ∃ Q x X, fits k Q x X ∧ m*(Q-total X k) ≤ Q
def best (k) := peak (close k)
def cost (n) := best (Signals.time n)
end Reciprocals

def sixtyEighthEntry := Reciprocals.cost sixtySeventhEntry

namespace Reciprocals
theorem trim {l : List Nat} {x} (h : x ∈ l) :
    ∃ r : List Nat, l.length = r.length+1 ∧ l.sum = x+r.sum ∧ l.prod = x*r.prod ∧
    (∀ y, y ∈ l → y ≠ x → y ∈ r) := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  refine ⟨s++t,?_,?_,?_,?_⟩
  · simp [Nat.add_assoc]
  · simp [Nat.add_left_comm]
  · simp [Nat.mul_left_comm]
  intro y a b
  simp [b] at a
  simpa

theorem small {l : List Nat} {d} (u : ∀ a ∈ l, a ≤ d) : l.prod ≤ d^l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm _ d]
    exact Nat.mul_le_mul (u _ List.mem_cons_self) (ih (fun _ p => u _ (List.mem_cons_of_mem _ p)))

theorem low {l : List Nat} {d} (u : ∀ a ∈ l, d < a) : l.length*(d+1) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm a]
    exact Nat.add_le_add (ih (fun _ p => u _ (List.mem_cons_of_mem _ p))) (u _ List.mem_cons_self)

theorem average {l : List Nat} {d} (p : l.sum ≤ l.length*d) : l.prod ≤ d^l.length := by
  generalize e : l.length = k at *
  induction k using Nat.strongRecOn generalizing l with
  | ind k ih =>
    by_cases h : ∀ a ∈ l, a ≤ d
    · rw [← e];exact small h
    obtain ⟨a,f⟩ := Classical.not_forall.mp h
    obtain ⟨b,s⟩ := Classical.not_imp.mp f
    have w : ∃ y ∈ l, y ≤ d := by
      by_cases v : ∃ y ∈ l, y ≤ d
      · exact v
      have g := low (l:=l) (d:=d) (fun y t => Nat.lt_of_not_ge (fun z => v ⟨_,t,z⟩))
      have x := List.length_pos_of_mem b
      rw [e,Nat.mul_add,Nat.mul_one] at g
      omega
    obtain ⟨y,g,t⟩ := w
    obtain ⟨r,h1,h2,h3,h4⟩ := trim b
    obtain ⟨m,v1,v2,v3,_⟩ := trim (h4 y g (by omega))
    have u : ((a+y-d)::m).sum ≤ (m.length+1)*d := by
      rw [List.sum_cons]
      rw [show k = m.length+1+1 by omega,Nat.succ_mul (m.length+1)] at p
      omega
    have j := ih _ (by omega : m.length+1 < k) (l:=((a+y-d)::m)) rfl u
    have q : a*y ≤ d*(a+y-d) := by
      obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show d ≤ a by omega)
      obtain ⟨j,b⟩ := Nat.exists_eq_add_of_le t
      rw [show a+y-d = i+y by omega,e,b]
      have := Nat.zero_le (i*j)
      grind
    rw [List.prod_cons] at j
    rw [h3,v3,← Nat.mul_assoc,show k = m.length+1+1 by omega,Nat.pow_succ,Nat.mul_comm _ d]
    exact Nat.le_trans (Nat.mul_le_mul_right _ q)
      (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ j)

def mul (f g : Rate) : Rate := fun i => f i * g i
def prod (f : Rate) : Rate
  | 0 => 1
  | k+1 => prod f k * f k

theorem balance {a b x : Rate} {k}
    (u : ∀ j, j ≤ k → total a j ≤ total b j)
    (h : ∀ i j, i ≤ j → j < k → x i ≤ x j)
    (z) (c : ∀ i, i < k → x i ≤ z) :
    total (mul x b) k + z*total a k ≤ total (mul x a) k + z*total b k := by
  induction k generalizing z with
  | zero => simp [total]
  | succ k ih =>
    have f := ih (fun _ l => u _ (by omega)) (fun _ _ v g => h _ _ v (by omega))
      (x k) (fun _ l => h _ _ (by omega) (by omega))
    have t := u (k+1) (Nat.le_refl _)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (c k (by omega))
    have p := Nat.mul_le_mul_left i t
    rw [total,total] at p
    simp only [total,mul,Nat.mul_add,Nat.add_mul] at p ⊢
    omega

theorem weighted {a b x : Rate} {k}
    (u : ∀ j, j < k → total a j ≤ total b j) (p : total b k ≤ total a k)
    (h : ∀ i j, i ≤ j → j < k → x i ≤ x j) :
    total (mul x b) k ≤ total (mul x a) k := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k =>
    have q := balance (k:=k) (x:=x) (fun _ v => u _ (by omega))
      (fun i j l w => h i j l (by omega)) (x k) (fun _ v => h _ _ (by omega) (by omega))
    have t := Nat.mul_le_mul_left (x k) p
    simp only [total,mul,Nat.mul_add] at t ⊢
    omega

theorem stats (a : Rate) (k) :
    ((List.range k).map a).sum = total a k ∧ ((List.range k).map a).prod = prod a k := by
  induction k with
  | zero => simp [prod,total]
  | succ k ih => simp [List.range_succ,ih,total,prod]

theorem means {a : Rate} {d k} (h : total a k ≤ k*d) : prod a k ≤ d^k := by
  obtain ⟨u,v⟩ := stats a k
  have r := average (l:=(List.range k).map a) (d:=d) (by simpa [u])
  simpa [v] using r

def unit (d : Nat) : Rate := fun _ => d

theorem scaled (x : Rate) (d k) : total (mul x (unit d)) k = total x k*d := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,total,Nat.add_mul];rfl

theorem costed {a X : Rate} {k Q} (s : ∀ j, j < k → a j*X j = Q) :
    total (mul a X) k = k*Q ∧ prod a k * prod X k = Q^k := by
  induction k with
  | zero => simp [prod,total]
  | succ k ih =>
    obtain ⟨v,p⟩ := ih (fun j l => s _ (by omega))
    have y := s k (by omega)
    constructor
    · rw [total,v,Nat.succ_mul,mul,y]
    rw [prod,prod,Nat.pow_succ,← p,← y]
    ac_rfl

theorem distribute (a X k) : prod (mul a X) k = prod a k * prod X k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod,prod,prod,ih,mul];ac_rfl

theorem exchange {x y X Y : Rate} {k Q D}
    (f : fits k Q x X) (g : fits k D y Y)
    (h : ∀ i, i < k → total X i*D ≤ total Y i*Q)
    (r : total Y k*Q ≤ total X k*D) :
    prod x k ≤ prod y k := by
  obtain ⟨p,u,c,_⟩ := f
  obtain ⟨b,v,_⟩ := g
  have q := weighted (a:=mul X (unit D)) (b:=mul Y (unit Q))
    (fun i t => by rw [scaled,scaled];exact h i t) (by rw [scaled,scaled];exact r) c
  have e (H : Rate) (d : Nat) : mul x (mul H (unit d)) = mul (mul x H) (unit d) := by
    funext i
    simp only [mul,Nat.mul_assoc]
  rw [e,e,scaled,scaled,(costed u).1,Nat.mul_right_comm] at q
  have z := means (Nat.le_of_mul_le_mul_right q p)
  rw [distribute,← (costed v).2] at z
  have a := Nat.pow_pos b (n:=k)
  rw [← (costed v).2] at a
  have j : 0 < prod Y k := by
    by_cases t : prod Y k = 0
    · rw [t,Nat.mul_zero] at a;omega
    omega
  exact Nat.le_of_mul_le_mul_right z j

theorem divides {k Q x X} (h : fits k Q x X) :
    Q ∣ prod x k * total X k := by
  have q := h.2.1
  clear h
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,prod,Nat.mul_add, Nat.mul_right_comm (prod x k) (x k) (total X k),
      Nat.mul_assoc (prod x k) (x k) (X k),q k (by omega)]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd (ih (fun _ a => q _ (by omega))) _)
      (Nat.dvd_mul_left ..)

theorem gap {k Q x X} (h : fits k Q x X) :
    Q ≤ prod x k * (Q-total X k) := by
  have p : 0 < prod x k := by
    have v := Nat.pow_pos h.1 (n:=k)
    rw [← (costed h.2.1).2] at v
    by_cases e : prod x k = 0
    · rw [e,Nat.zero_mul] at v;omega
    omega
  apply Nat.le_of_dvd (Nat.mul_pos p (Nat.sub_pos_of_lt h.2.2.2))
  rw [Nat.mul_sub]
  exact Nat.dvd_sub (Nat.dvd_mul_left ..) (divides h)

end Reciprocals

end
end TreeColors

/- ColorSylvester.lean -/
namespace TreeColors
noncomputable section
namespace Reciprocals

def cash : Rate
  | 0 => 1
  | j+1 => cash j*(cash j+1)
def den (i) := cash i+1
def share (k i) := cash k/den i

theorem grows (k) : k < cash k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [cash]
    have := Nat.le_mul_of_pos_left (cash k+1) (show 0 < cash k by omega)
    omega

theorem up (i j : Nat) (h : i ≤ j) : cash i ≤ cash j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [cash]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (by omega))

theorem bills {i k} (h : i < k) : den i * share k i = cash k := by
  apply Nat.mul_div_cancel'
  induction h with
  | refl => exact Nat.dvd_mul_left ..
  | step _ ih => rw [cash]; exact Nat.dvd_mul_right_of_dvd ih _

theorem priceTag (k) : prod den k = cash k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod,ih];rfl

theorem account {i k} (h : i ≤ k) :
    cash i*total (share k) i + cash k = cash i*cash k := by
  induction i with
  | zero => simp [cash,total]
  | succ i ih =>
    specialize ih (by omega)
    have a := bills h
    change (cash i+1) * share k i = _ at a
    have b := congrArg (fun t => (cash i+1)*t) ih
    rw [cash,total,Nat.mul_add,Nat.mul_assoc (cash i) (cash i+1) (share k i),a]
    grind

theorem witness (k) : total (share k) k + 1 = cash k := by
  have h := grows k
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < cash k)
  rw [Nat.mul_add,Nat.mul_one]
  exact account (Nat.le_refl k)

theorem legal (k) : fits k (cash k) den (share k) := by
  have g := grows k
  have h := witness k
  exact ⟨by omega,fun i p => bills p,fun i j l _ => Nat.succ_le_succ (up i j l),by omega⟩

theorem attained (k) : close k (cash k) := by
  refine ⟨_,_,_,legal k,?_⟩
  rw [show cash k-total (share k) k = 1 by have := witness k;omega,Nat.mul_one]
  exact Nat.le_refl _

theorem ratios {i D Q u v : Nat} (p : 0 < i) (h : 0 < D) (e : i*v+D=i*D) :
    Q+i*u ≤ i*Q ↔ u*D ≤ v*Q := by
  have a := congrArg (fun t => t*Q) e
  change (i*v+D)*Q = (i*D)*Q at a
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_right_comm, Nat.mul_comm D Q] at a
  conv => lhs; rw [← Nat.mul_le_mul_right_iff h,Nat.add_mul,Nat.mul_assoc]
  conv => rhs; rw [← Nat.mul_le_mul_left_iff p]
  omega

theorem subtotal (f : Rate) {j k} (l : j ≤ k) : total f j ≤ total f k := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem shorter {k Q x X i} (h : fits k Q x X) (l : i ≤ k) : fits i Q x X :=
  ⟨h.1,fun j e => h.2.1 j (by omega),fun a b g p => h.2.2.1 a b g (by omega),
    Nat.lt_of_le_of_lt (subtotal _ l) h.2.2.2⟩

theorem curtiss {k Q x X} (h : fits k Q x X) : Q ≤ cash k*(Q-total X k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have u := grows k
    have b (i) (e : i ≤ k) :=
      ratios (u:=total X i) (Q:=Q) (Nat.lt_of_le_of_lt (Nat.zero_le _) (grows i))
        (show 0 < cash k by omega) (account e)
    have f (i) (l : i < k) :
        total X i*cash k ≤ total (share k) i * Q := by
      have p := ih i l (shorter h (Nat.le_of_lt l))
      rw [Nat.mul_sub] at p
      have := h.1
      exact (b i (by omega)).mp (by omega)
    by_cases e : total X k*cash k ≤ total (share k) k*Q
    · have := (b _ (Nat.le_refl k)).mpr e
      rw [Nat.mul_sub]
      omega
    have c := exchange h (legal k) f (Nat.le_of_not_ge e)
    rw [priceTag] at c
    exact Nat.le_trans (gap h) (Nat.mul_le_mul_right _ c)

theorem sharp (k) : best k = cash k := by
  have q : ∀ m, close k m → m ≤ cash k := by
    rintro m ⟨Q,x,X,h,e⟩
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans e (curtiss h))
      (Nat.sub_pos_of_lt h.2.2.2)
  have p : Peak (close k) (best k) := hasPeak q ⟨_,attained k⟩
  exact Nat.le_antisymm (q _ p.1) (p.2 _ (attained k))

theorem large (k) : k < best k := by rw [sharp]; exact grows k
end Reciprocals

theorem sixtySeventhLarge : 256 ≤ sixtySeventhEntry :=
  Nat.le_trans sixtySixthLarge (Nat.le_of_lt sixtySeventhWins)

namespace PlotScale
theorem sixtyEighthJump :
    repeatOp unit (Signals.depth sixtySeventhEntry) sixtySeventhEntry < sixtyEighthEntry :=
  Nat.lt_trans (Signals.lower sixtySeventhLarge) (Reciprocals.large _)
end PlotScale

theorem sixtyEighthWins : sixtySeventhEntry < sixtyEighthEntry := by
  have h := sixtySeventhLarge
  have b : sixtySeventhEntry ≤ Signals.depth sixtySeventhEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth sixtySeventhEntry))
    PlotScale.sixtyEighthJump

end
end TreeColors

/- ColorWave.lean -/
namespace TreeColors
noncomputable section
namespace Wave

abbrev Seq := Nat → Int
def sum (f : Seq) : Seq
  | 0 => 0
  | i+1 => sum f i + f i
def raw (f : Seq) (i r : Nat) := sum (fun j => f (i+j)) r
def energy (f : Seq) (p r : Nat) := sum (fun i => raw f i r ^ 2) p
def meter (m p : Nat) (f : Seq) : Seq :=
  fun j => 4^(m+1-j) * energy f p (2^j)
inductive mix (m : Nat) : Seq → Prop
  | empty : mix m (fun _ => 0)
  | one {p : Nat} {f : Seq} (pos : 0 < p) (cycle : ∀ i, f (i+p) = f i) : mix m (meter m p f)
  | add {f g} : mix m f → mix m g → mix m (fun j => f j + g j)
  | times {f} (a : Nat) : mix m f → mix m (fun j => a * f j)
def loss (E : Seq) (j) := E j - E (j+1)
def enough (m b : Nat) :=
  ∀ E, mix m E → 0 < E 0 → ∃ j, j ≤ m ∧ 2^(j+1) ≤ b ∧ m*loss E j < E 0
def required (m) := minimum (enough m)
def cost (n) := required (Signals.time n)
end Wave

def sixtyNinthEntry := Wave.cost sixtyEighthEntry

namespace Wave
variable {m : Nat} {E : Seq}

theorem nonneg (h : mix m E) (j : Nat) : 0 ≤ E j := by
  induction h with
  | empty => exact Int.le_refl _
  | @one p f a c =>
    apply Int.mul_nonneg (Int.pow_nonneg (by decide))
    unfold energy
    clear a c
    induction p with
    | zero => exact Int.le_refl _
    | succ p ih => rw [sum];exact Int.add_nonneg ih (by rw [Int.pow_succ,Int.pow_one];exact Modes.square _)
  | add _ _ u v => exact Int.add_nonneg u v
  | times a _ ih => exact Int.mul_nonneg (Int.natCast_nonneg _) ih

theorem upper (m) : enough m (2^(m+1)) := by
  intro f h p
  apply Classical.byContradiction
  intro no
  have step (j) (s : j ≤ m) : f 0 ≤ m*loss f j := by
    apply Int.le_of_not_gt
    exact fun t => no ⟨_,s,Nat.pow_le_pow_right (by decide) (by omega),t⟩
  have rest (j) (g : j ≤ m+1) : (j:Int)*f 0 + m*f j ≤ m*f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      have a := step j (by omega)
      rw [loss,Int.mul_sub] at a
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  have t := rest (m+1) (Nat.le_refl _)
  rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at t
  have q := Int.mul_nonneg (Int.natCast_nonneg m) (nonneg h (m+1))
  omega

theorem split (f : Seq) (a b : Nat) : sum f (a+b) = sum f a + sum (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [sum]
  | succ b ih =>
    rw [← Nat.add_assoc,sum,ih,sum]
    omega

theorem congr {f g : Seq} {a} (p : ∀ i, i < a → f i = g i) : sum f a = sum g a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [sum,sum,p a (by omega),ih (fun i v => p i (by omega))]

theorem sumLe {f g : Seq} {a} (p : ∀ i, i < a → f i ≤ g i) : sum f a ≤ sum g a := by
  induction a with
  | zero => exact Int.le_refl _
  | succ a ih =>
    rw [sum,sum]
    exact Int.add_le_add (ih (fun _ v => p _ (by omega))) (p a (by omega))

theorem linear (f g : Seq) (u v : Int) (a) :
    sum (fun i => u*f i + v*g i) a = u*sum f a + v*sum g a := by
  induction a with
  | zero => simp [sum]
  | succ a ih => rw [sum,ih,sum,sum];grind

theorem constant (v : Int) (n) : sum (fun _ => v) n = (n:Int)*v := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem shift {f : Seq} {p} (e : ∀ i, f (i+p) = f i) (b) :
    sum (fun i => f (b+i)) p = sum f p := by
  have u := split f b p
  rw [Nat.add_comm,split f p b] at u
  have g : (fun i => f (p+i)) = f := funext (fun i => by rw [Nat.add_comm,e])
  rw [g] at u
  omega

theorem pair (f : Seq) (i r : Nat) :
    raw f i (2*r) = raw f i r + raw f (i+r) r := by
  unfold raw
  rw [Nat.two_mul,split]
  simp only [Nat.add_assoc]

theorem decreases {f : Seq} {p} (u : ∀ i, f (i+p) = f i) (r : Nat) :
    energy f p (2*r) ≤ 4*energy f p r := by
  let a i := raw f i r ^ 2
  have h (i) : a (i+p) = a i := by
    unfold a raw
    simp only [Nat.add_right_comm i p,u]
  have t : energy f p (2*r) ≤ sum (fun i => 2*a i + 2*a (r+i)) p := by
    apply sumLe
    intro i _
    rw [pair,Nat.add_comm r i]
    unfold a
    have := Modes.square (raw f i r - raw f (i+r) r)
    grind
  change _ ≤ 4*sum a p
  rw [linear a (fun i => a (r+i)),shift h] at t
  omega

end Wave

end
end TreeColors

/- ColorPeriodic.lean -/
namespace TreeColors
noncomputable section
namespace Wave

def square (L : Nat) : Seq := fun i => if i % (L+L) < L then 1 else -1

theorem period (L i : Nat) : square L (i+(L+L)) = square L i := by
  simp [square]

theorem half {L} (p : 0 < L) (i : Nat) : square L (i+L) = -square L i := by
  have t := Nat.mod_lt i (by omega : 0 < L+L)
  unfold square
  rw [← Nat.mod_add_mod]
  by_cases h : i % (L+L) < L
  · rw [Nat.mod_eq_of_lt (by omega : i % (L+L)+L < L+L),
      ite_eq_right (by omega),ite_eq_left h]
  rw [show i%(L+L)+L = i%(L+L)-L+(L+L) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i%(L+L)-L < L+L),
      ite_eq_left (by omega),ite_eq_right h]
  rfl

theorem negRaw {L} (p : 0 < L) (i r) : raw (square L) (i+L) r = -raw (square L) i r := by
  induction r with
  | zero => rfl
  | succ j ih =>
    unfold raw at *
    rw [sum,sum,ih,Nat.add_right_comm i L,half p]
    omega

theorem gone {L} (p : 0 < L) : energy (square L) (L+L) (2*L) = 0 := by
  have h (i) : raw (square L) i (2*L) = 0 := by rw [pair,negRaw p];omega
  simp [energy,h,constant]

theorem plate {L i r : Nat} (u : i+r ≤ L) : raw (square L) i r = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    specialize ih (by omega)
    unfold raw at *
    rw [sum,ih,square,Nat.mod_eq_of_lt (by omega : i+r < L+L),
      ite_eq_left (by omega),Int.natCast_succ]

theorem slope {L i r : Nat} (a : i ≤ L) (p : r ≤ L) (b : L ≤ i+r) :
    raw (square L) i r = 2*((L:Int)-i)-r := by
  induction r with
  | zero =>
    have := Nat.le_antisymm a (by omega)
    simp [this,raw,sum]
  | succ r ih =>
    by_cases g : L ≤ i+r
    · specialize ih (by omega) g
      unfold raw at *
      rw [sum,ih,square,Nat.mod_eq_of_lt (by omega : i+r < L+L),ite_eq_right (by omega)]
      omega
    rw [plate (by omega)]
    omega

theorem squares (n : Nat) (r : Int) :
    3*sum (fun j => (r-2*(j:Int))^2) n =
    3*n*r^2 - 6*r*n*(n-1: Int) + 2*n*(n-1:Int)*(2*n-1:Int) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,Int.natCast_succ];grind

theorem spectrum {L r} (p : 0 < L) (h : r ≤ L) :
    3*energy (square L) (L+L) r = 6*(L:Int)*r^2 - 4*((r:Int)^3-r) := by
  let f i := raw (square L) i r ^ 2
  have q : (fun j => f (L+j)) = f := by
    funext j
    simp only [f,Nat.add_comm L j,negRaw p]
    grind
  have a : sum f (L-r) = ((L:Int)-r)*r^2 := by
    rw [← Int.ofNat_sub h,← constant]
    apply congr
    intro i b
    unfold f
    rw [plate (by omega)]
  have b : sum (fun i => f (L-r+i)) r = sum (fun i => ((r:Int)-2*i)^2) r := by
    apply congr
    intro i t
    unfold f
    rw [slope (by omega) h (by omega)]
    congr 1
    omega
  have k := split f (L-r) r
  rw [Nat.sub_add_cancel h,a,b] at k
  change 3*sum f (L+L) = _
  rw [split,q,k]
  have y := squares r r
  grind

theorem squareOff {d j : Nat} (h : d < j) :
    energy (square (2^d)) (2^d+2^d) (2^j) = 0 := by
  induction h with
  | refl => rw [Nat.pow_succ,Nat.mul_comm];exact gone (Nat.pow_pos (by decide))
  | @step j _ ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^j)]
    have s := decreases (period (2^d)) (2^j)
    have b : 0 ≤ energy (square (2^d)) (2^d+2^d) (2*2^j) := by
      have t := nonneg (mix.one (m:=j) (p:=2^d+2^d) (f:=square (2^d))
        (by have := Nat.lt_two_pow_self (n:=d);omega) (period _)) (j+1)
      simpa [meter,Nat.pow_succ,Nat.mul_comm] using t
    omega

end Wave

end
end TreeColors

/- ColorSpectrum.lean -/
namespace TreeColors
noncomputable section
namespace Wave

def signal (m d : Nat) := meter m (2^d+2^d) (square (2^d))
def drain (L r : Nat) :=
  4*energy (square L) (L+L) r - energy (square L) (L+L) (2*r)
theorem freq {L r} (p : 0 < L) (s : 2*r ≤ L) :
    3*drain L r = 16*(r:Int)^3 + 8*r := by
  have a := spectrum p (r:=r) (by omega)
  have b := spectrum p s
  rw [Int.natCast_mul, show ((↑(2:Nat)):Int) = 2 by rfl] at b
  unfold drain
  grind

theorem last {L} (p : 0 < L) : 3*drain L L = 8*(L:Int)^3 + 16*L := by
  have := spectrum p (Nat.le_refl L)
  rw [drain,gone p]
  grind

theorem dbl {i d : Nat} (p : i < d) :
    4*drain (2^d) (2^i) ≤ drain (2^d) (2^(i+1)) := by
  have a : 0 < 2^d := Nat.pow_pos (by decide)
  have b := freq (r:=2^i) a (by rw [Nat.mul_comm,← Nat.pow_succ];exact Nat.pow_le_pow_right (by decide) p)
  rcases Nat.lt_or_eq_of_le p with f|f
  · have c := freq (r:=2^(i+1)) a (by rw [Nat.mul_comm,← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) f)
    rw [Nat.pow_succ 2 i] at c ⊢
    rw [Int.natCast_mul,show ((↑(2:Nat)):Int) = 2 by rfl] at c
    have s : (1:Int) ≤ (↑(2^i:Nat):Int) := by have := Nat.lt_two_pow_self (n:=i);omega
    have z := Int.mul_nonneg (by omega : (0:Int) ≤ (↑(2^i:Nat):Int) - 1)
      (Int.mul_nonneg (by omega : (0:Int) ≤ (↑(2^i:Nat):Int))
        (by omega : (0:Int) ≤ (↑(2^i:Nat):Int)+1))
    grind
  subst d
  have c := last a
  rw [Nat.pow_succ 2 i] at c b ⊢
  rw [Int.natCast_mul,show ((↑(2:Nat)):Int) = 2 by rfl] at c
  grind

variable {d m i : Nat}
theorem tick (h : i ≤ m) : loss (signal m d) i = 4^(m-i)*drain (2^d) (2^i) := by
  unfold loss signal meter
  simp only [show m+1-i = m-i+1 by omega, show m+1-(i+1) = m-i by omega,
    Nat.pow_succ 2 i,Nat.mul_comm (2^i) 2,Int.pow_succ,drain]
  grind

theorem rising (h : d ≤ m) (l : i < d) :
    loss (signal m d) i ≤ loss (signal m d) (i+1) := by
  rw [tick (by omega),tick (by omega),show m-i = m-(i+1)+1 by omega,Int.pow_succ,Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left (dbl l) (Int.pow_nonneg (by decide))

theorem positive (h : d ≤ m) : 0 < loss (signal m d) d := by
  rw [tick h]
  apply Int.mul_pos (Int.pow_pos (by decide))
  have p := Nat.lt_two_pow_self (n:=d)
  have z := last (by omega : 0 < 2^d)
  have q : 0 < (↑(2^d:Nat):Int)^3 := Int.pow_pos (by omega)
  omega

theorem dead (m) (h : d < i) : signal m d i = 0 := by simp [signal,meter,squareOff h]
theorem allowed (m d) : mix m (signal m d) :=
  .one (by have := Nat.lt_two_pow_self (n:=d);omega) (period _)

end Wave

end
end TreeColors

/- ColorFlatten.lean -/
namespace TreeColors
noncomputable section
namespace Wave

structure Level (m k : Nat) (E : Seq) (T : Int) : Prop where
  real : mix m E
  pos : 0 < T
  off : E m = 0
  upper : ∀ i, i < m → loss E i ≤ T
  slope : ∀ i, i < k → loss E i ≤ loss E (i+1)
  exactAt : ∀ i, k ≤ i → i < m → loss E i = T

variable {m k : Nat} {E : Seq} {T : Int}

def blend (D g : Int) (E F : Seq) : Seq := fun i => D*E i + g*F i
theorem spec (D g E F i) :
    loss (blend D g E F) i = D*loss E i + g*loss F i := by
  simp only [loss,blend]
  grind

theorem added {D g E F} (p : 0 ≤ D) (q : 0 ≤ g) (a : mix m E) (b : mix m F) :
    mix m (blend D g E F) := by
  have h := mix.add (mix.times D.toNat a) (mix.times g.toNat b)
  unfold blend
  simpa only [Int.toNat_of_nonneg p,Int.toNat_of_nonneg q] using h

theorem flatten (h : k < m) (a : Level m (k+1) E T) :
    ∃ F U, Level m k F U := by
  let s := signal m k
  let D := loss s k
  let g := T-loss E k
  have p : 0 < D := positive (Nat.le_of_lt h)
  have t := a.upper k h
  have q : 0 ≤ g := by unfold g;omega
  let B := blend D g E s
  have peak : loss B k = D*T := by
    unfold B
    rw [spec]
    change D*loss E k+g*D = _
    unfold g
    grind
  have slope (i) (u : i < k) : loss B i ≤ loss B (i+1) := by
    unfold B
    rw [spec,spec]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (a.slope _ (by omega)) (by omega))
      (Int.mul_le_mul_of_nonneg_left (rising (Nat.le_of_lt h) u) q)
  have flat (i) (u : k ≤ i) (v : i < m) : loss B i = D*T := by
    rcases Nat.lt_or_eq_of_le u with d|d
    · unfold B
      have z : loss s i = 0 := by
        rw [loss];unfold s;rw [dead _ d,dead _ (show k < i+1 by omega)];omega
      rw [spec,a.exactAt i d v,z,Int.mul_zero,Int.add_zero]
    rwa [← d]
  have mono (i j) (b : i ≤ j) (l : j ≤ k) : loss B i ≤ loss B j := by
    induction b with
    | refl => exact Int.le_refl _
    | step _ ih => exact Int.le_trans (ih (by omega)) (slope _ (by omega))
  refine ⟨B,D*T,added (by omega) q a.real (allowed _ _),Int.mul_pos p a.pos,?_,?_,slope,flat⟩
  · change D*E m + g*signal m k m = 0
    rw [a.off,dead _ h];simp
  intro i d
  rcases Nat.le_total i k with z|z
  · exact Int.le_trans (mono _ _ z (Nat.le_refl _)) (Int.le_of_eq peak)
  exact Int.le_of_eq (flat _ z d)

theorem uniform (m) : ∃ E T, Level m 0 E T := by
  have h (j : Nat) (u : j ≤ m) : ∃ E T, Level m (m-j) E T := by
    induction j with
    | zero =>
      exact ⟨_,1,.empty,by decide,rfl,fun _ _ => by simp [loss],
        fun _ _ => Int.le_refl _,fun _ q p => False.elim (by omega)⟩
    | succ j ih =>
      obtain ⟨E,T,a⟩ := ih (by omega)
      rw [show m-j = m-(j+1)+1 by omega] at a
      exact flatten (by omega) a
  simpa using h m (Nat.le_refl m)

theorem neverRise (h : mix m E) (j) (l : j ≤ m) : E (j+1) ≤ E j := by
  induction h with
  | empty => exact Int.le_refl _
  | add _ _ a b => exact Int.add_le_add a b
  | times _ _ a => exact Int.mul_le_mul_of_nonneg_left a (Int.natCast_nonneg _)
  | @one p f s v =>
    unfold meter
    rw [show m+1-j = m-j+1 by omega,show m+1-(j+1) = m-j by omega,
      Nat.pow_succ,Nat.mul_comm (2^j),Int.pow_succ,Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left (decreases v _) (Int.pow_nonneg (by decide))

theorem exactDrop (h : Level m 0 E T) : E 0 = m*T := by
  have q (j) (p : j ≤ m) : E 0 = j*T + E j := by
    induction j with
    | zero => simp
    | succ i ih =>
      specialize ih (by omega)
      have r := h.exactAt i (Nat.zero_le _) p
      rw [loss] at r
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  simpa [h.off] using q m (Nat.le_refl _)

theorem necessary (p : 0 < m) {b} (h : enough m b) : 2^(m+1) ≤ b := by
  obtain ⟨E,T,z⟩ := uniform m
  have y := exactDrop z
  have g : 0 < E 0 := by rw [y];exact Int.mul_pos (by omega) z.pos
  obtain ⟨j,d,w,q⟩ := h _ z.real g
  by_cases a : j < m
  · rw [z.exactAt j (Nat.zero_le _) a,y] at q
    exact False.elim (Int.lt_irrefl _ q)
  rwa [show m=j by omega]

theorem sharp (p : 0 < m) : required m = 2^(m+1) := by
  have r := minimumSpec (P:=enough m) ⟨_,upper m⟩
  exact Nat.le_antisymm (r.2 _ (upper m)) (necessary p r.1)

theorem lower {n} (h : 256 ≤ n) : repeatOp PlotScale.unit (Signals.depth n) n < cost n := by
  have u := Signals.lower h
  rw [cost,sharp (by omega)]
  exact Nat.lt_trans u (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
end Wave

theorem sixtyEighthLarge : 256 ≤ sixtyEighthEntry :=
  Nat.le_trans sixtySeventhLarge (Nat.le_of_lt sixtyEighthWins)

namespace PlotScale
theorem sixtyNinthJump :
    repeatOp unit (Signals.depth sixtyEighthEntry) sixtyEighthEntry < sixtyNinthEntry :=
  Wave.lower sixtyEighthLarge
end PlotScale

theorem sixtyNinthWins : sixtyEighthEntry < sixtyNinthEntry := by
  have h := sixtyEighthLarge
  have b : sixtyEighthEntry ≤ Signals.depth sixtyEighthEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth sixtyEighthEntry))
    PlotScale.sixtyNinthJump

end
end TreeColors

/- ColorQuotes.lean -/
namespace TreeColors
noncomputable section
namespace Quotes

inductive Request where
  | stop
  | ask (go : Nat → Request)
open Request

def value : Request → Rate
  | stop => fun x => x+1
  | ask go => fun x =>
    let y := value (go 0) x
    value (go y) (x+y)

def level : Nat → Request → Request
  | 0 => fun s => ask (fun _ => s)
  | j+1 => fun s => ask (fun a => repeatOp (level j) a s)

def schedule (s : Request) := ask (fun y => repeatOp (level y) y s)
def cost (n : Nat) := value (repeatOp schedule n stop) n
end Quotes

def seventiethEntry := Quotes.cost sixtyNinthEntry

namespace Quotes
open Request Vectors

theorem gain (s) (x) : x < value s x := by
  induction s generalizing x with
  | stop => exact Nat.lt_succ_self _
  | ask g h => exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (h _ _)

theorem charge (s j x) : value (level (j+1) s) x =
    value (repeatOp (level j) (value s x) s) (x+value s x) := rfl

theorem step (s x) : value (schedule s) x =
    value (repeatOp (level (value s x)) (value s x) s) (x+value s x) := rfl

def leads (s : Request) (d : Nat) := ∀ x y, x ≤ y → finish d x ≤ value s y

theorem wait {d s} (q : leads s d) (k x y) (l : x ≤ y) :
    repeatOp (finish d) (k+1) x ≤ value (repeatOp (level 0) k s) y := by
  induction k generalizing x y with
  | zero => exact q x y l
  | succ k ih =>
    let z := repeatOp (finish d) (k+1) x
    let w := repeatOp (level 0) k s
    have h : z ≤ value w y := ih _ _ l
    have r := ih z (y+value w y) (by omega)
    exact Nat.le_trans (Register.more d z (show 1 ≤ k+1 by omega)) r

theorem up {d s} (q : leads s d) : leads (level 1 s) (d+1) := by
  intro x y l
  rw [charge]
  have g := gain s y
  exact Nat.le_trans (Register.more d x (show x+1 ≤ value s y + 1 by omega))
    (wait q _ _ _ (by omega))

theorem count (s d) : leads (repeatOp (level 1) d s) d := by
  induction d with
  | zero => exact fun _ _ h => Nat.lt_of_le_of_lt h (gain _ _)
  | succ _ ih => exact up ih

theorem second (s x) (h : 4 ≤ x) : PlotScale.unit (value s x) < value (level 2 s) x := by
  rw [charge]
  have g := gain s x
  have r := Reactor.payoff (by omega : 4 ≤ value s x)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) r)
    (count s _ _ _ (Nat.le_add_left _ _))

theorem liftLevel (d s x) (h : 4 ≤ x) :
    Stair.layer d (value s x) < value (level (d+2) s) x := by
  induction d generalizing s x with
  | zero => exact second _ _ h
  | succ d ih =>
    let y := value s x
    have a : x < y := gain _ _
    let z := x+y
    have b : 4 ≤ z := by unfold z; omega
    have e (k) : repeatOp (Stair.layer d) k y <
        value (repeatOp (level (d+2)) k s) z := by
      induction k with
      | zero => exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (gain _ _)
      | succ k p =>
        have t := Stair.iterUp (Stair.grows d) (by omega : 4 ≤ y) k
        rw [repeatOp,repeatOp]
        exact Nat.lt_of_le_of_lt (Stair.mono d _ _ (by omega) (Nat.le_of_lt p)) (ih _ _ b)
    rw [show d+1+2=d+2+1 by omega,charge]
    exact e y

theorem large (s x) (h : 4 ≤ x) :
    Stair.layer (value s x-2) (value s x) < value (schedule s) x := by
  let y := value s x
  have g : x < y := gain _ _
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  rw [step]
  change Stair.layer (y-2) y < value (repeatOp (level y) y s) (x+y)
  conv => rhs; arg 1; arg 2; rw [e]
  rw [repeatOp]
  let v := repeatOp (level y) k s
  have a := gain v (x+y)
  have b := liftLevel (y-2) v (x+y) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ y)] at b
  exact Nat.lt_of_le_of_lt (Stair.mono _ _ _ (by omega) (by omega)) b

def pay (n i : Nat) := value (repeatOp schedule i stop) n

theorem advance {n} (h : 4 ≤ n) (i) :
    Stair.layer (pay n i-2) (pay n i) < pay n (i+1) := large _ _ h

theorem initial (n i) : n < pay n i := gain _ _
theorem order {n} (h : 4 ≤ n) : Increases (pay n) := by
  apply increasesOfStep
  intro i
  exact Nat.lt_trans (Stair.grows _ _ (Nat.le_trans h (Nat.le_of_lt (initial n i)))) (advance h i)

theorem growth {n} (h : 4 ≤ n) (i) : PlotScale.unit (pay n i) < pay n (i+1) := by
  have a := initial n i
  exact Nat.lt_of_le_of_lt (Stair.higher (r:=0) (by omega : 4 ≤ pay n i) (Nat.zero_le _)) (advance h i)

theorem double {n} (h : 4 ≤ n) : Plans.haul n < pay n 2 := by
  have u := initial n 0
  have a := PlotScale.rise h
  have b := Intervals.doubleNext h u
  have y := growth h 0
  have g : 2^n ≤ pay n 1 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt a))
      (Nat.le_trans b (Nat.le_of_lt y))
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Stair.mono _ _ _ h (Nat.le_of_lt (initial n 1)))
    (Stair.higher (by have := initial n 1;omega) (by omega))) (advance h 1)

theorem lower {n} (h : 4 ≤ n) :
    repeatOp PlotScale.unit (Plans.haul n) n < cost n := by
  have u := double h
  have y := initial n 2
  have a : n < Plans.haul n := Stair.grows _ _ h
  have b : repeatOp PlotScale.unit (Plans.haul n) n ≤ Stair.layer 1 (Plans.haul n) :=
    PlotScale.iterMono h (Nat.le_of_lt a) _
  have g := Stair.mono 1 _ _ (by omega : 4 ≤ Plans.haul n) (Nat.le_of_lt u)
  have w := Stair.higher (n:=pay n 2) (by omega) (show 1 ≤ pay n 2 - 2 by omega)
  have f := Nat.lt_of_le_of_lt (Nat.le_trans b (Nat.le_trans g w)) (advance h 2)
  exact Nat.lt_trans f (order h (by omega : 3 < n))
end Quotes

theorem sixtyNinthLarge : 256 ≤ sixtyNinthEntry :=
  Nat.le_trans sixtyEighthLarge (Nat.le_of_lt sixtyNinthWins)

namespace PlotScale
theorem seventiethJump :
    repeatOp unit (Plans.haul sixtyNinthEntry) sixtyNinthEntry < seventiethEntry :=
  Quotes.lower (Nat.le_trans (by decide) sixtyNinthLarge)
end PlotScale

theorem seventiethWins : sixtyNinthEntry < seventiethEntry := by
  have h := sixtyNinthLarge
  have b : sixtyNinthEntry < Plans.haul sixtyNinthEntry := Stair.grows _ _ (by omega)
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Plans.haul sixtyNinthEntry))
    PlotScale.seventiethJump

end
end TreeColors

/- ColorEdgeTour.lean -/
namespace TreeColors
noncomputable section
namespace Loops

inductive Walk (m : Nat) : Nat → List Nat → Prop
  | start : Walk m 0 []
  | take {v L t} : Walk m v L → t < 2*m →
      t%m = v → Walk m (t/2) (t::L)

def covers (m k : Nat) :=
  ∃ L, Walk m 0 L ∧ L.length = k ∧ ∀ t, t < 2*m → t ∈ L
def length (m) := minimum (covers m)
def windows (n) := length (2^Quotes.cost n)

end Loops

def seventyFirstEntry := Loops.windows seventiethEntry

namespace Loops

def seen (L : List Nat) (t : Nat) : Nat := if t ∈ L then 1 else 0
def mark (a b : Nat) : Nat := if a = b then 1 else 0

structure Valid (m v : Nat) (L : List Nat) : Prop where
  walk : Walk m v L
  distinct : L.Nodup
  inside : v < m
  prefer : ∀ i, i < m → i ∈ L → m+i ∈ L
  flow : ∀ i, i < m →
    seen L i + seen L (m+i) + mark v i =
    seen L (2*i) + seen L (2*i+1) + mark 0 i

theorem add {t L} (h : t ∉ L) (i : Nat) :
    seen (t::L) i = seen L i + mark t i := by
  by_cases p : t=i
  · subst t; simp [seen,mark,h]
  · simp [seen,mark,p,Ne.symm p]

theorem outflow {m v t : Nat} (a : t < 2*m) (b : t%m=v) {i} (h : i < m) :
    mark t i + mark t (m+i) = mark v i := by
  by_cases w : t < m
  · rw [Nat.mod_eq_of_lt w] at b
    unfold mark;split <;> split <;> split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at b
    unfold mark;split <;> split <;> split <;> omega

theorem inflow (t i : Nat) :
    mark t (2*i) + mark t (2*i+1) = mark (t/2) i := by
  unfold mark;split <;> split <;> split <;> omega

theorem take {m v L t} (p : Valid m v L) (a : t < 2*m) (b : t%m=v)
    (c : t ∉ L) (d : t < m → m+t ∈ L) : Valid m (t/2) (t::L) := by
  refine ⟨.take p.walk a b, List.nodup_cons.mpr ⟨c,p.distinct⟩, by omega, ?_, ?_⟩
  · intro i h u
    apply List.mem_cons.mpr
    rcases List.mem_cons.mp u with e | e
    · subst i;exact Or.inr (d h)
    · exact Or.inr (p.prefer i h e)
  · intro i h
    rw [add c, add c, add c, add c]
    have := outflow a b h
    have := inflow t i
    have := p.flow i h
    omega

theorem within {m v L} (p : Walk m v L) {j : Nat} (h : j ∈ L) : j < 2*m := by
  induction p with
  | start => cases h
  | take _ a _ ih =>
    rcases List.mem_cons.mp h with e|e
    · rw [e]; exact a
    · exact ih e

theorem size {m v L} (p : Valid m v L) : L.length ≤ 2*m := by
  have s : L ⊆ List.range (2*m) := fun _ h => List.mem_range.mpr (within p.walk h)
  have d := p.distinct.length_le_of_subset s
  rw [List.length_range] at d
  exact d

theorem finish {m v L} (p : Valid m v L) (left : v ∈ L) :
    v = 0 ∧ ∀ j, j < 2*m → j ∈ L := by
  have a := p.inside
  have cap (j : Nat) : seen L j ≤ 1 := by unfold seen;split <;> omega
  have one {j} (h : j ∈ L) : seen L j = 1 := by simp [seen,h]
  have z : v = 0 := by
    have f := p.flow v a
    rw [one left,one (p.prefer v a left),show mark v v = 1 by simp [mark]] at f
    have u := cap (2*v)
    have w := cap (2*v+1)
    unfold mark at f
    split at f <;> omega
  refine ⟨z,?_⟩
  subst v
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro b
    by_cases h : j=0
    · exact h ▸ left
    have c : j/2 < m := by omega
    have x := ih (j/2) (by omega) (by omega)
    have y := p.prefer (j/2) c x
    have f := p.flow (j/2) c
    rw [one x,one y] at f
    have u := cap (2*(j/2))
    have w := cap (2*(j/2)+1)
    have r : seen L j = 1 := by
      rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
      · exact (congrArg (seen L) e).trans (by omega)
      · exact (congrArg (seen L) e).trans (by omega)
    unfold seen at r
    split at r <;> first | assumption | contradiction

theorem full {m v L} (p : Valid m v L) (fuel : Nat) (h : 2*m < L.length+fuel) :
    covers m (2*m) := by
  induction fuel generalizing L v with
  | zero => have := size p;omega
  | succ k ih =>
    have a := p.inside
    by_cases q : m+v ∈ L
    · by_cases w : v ∈ L
      · obtain ⟨z,r⟩ := finish p w
        subst v
        have e : List.range (2*m) ⊆ L :=
          fun _ ht => r _ (List.mem_range.mp ht)
        have t := List.nodup_range.length_le_of_subset e
        rw [List.length_range] at t
        exact ⟨L,p.walk,Nat.le_antisymm (size p) t,r⟩
      · exact ih (take p (by omega) (Nat.mod_eq_of_lt a) w (fun _ => q))
          (by rw [List.length_cons];omega)
    · exact ih (take p (by omega) (by rw [Nat.add_mod_left,Nat.mod_eq_of_lt a]) q
        (by intro hh;omega)) (by rw [List.length_cons];omega)

theorem sharp {m} (h : 0 < m) : length m = 2*m := by
  have p : Valid m 0 [] := ⟨.start,.nil,h,by simp,by simp [seen]⟩
  have w := full p (2*m+1) (by simp)
  obtain ⟨⟨L,_,e,c⟩,s⟩ := minimumSpec (P:=covers m) ⟨_,w⟩
  have b : List.range (2*m) ⊆ L := fun _ u => c _ (List.mem_range.mp u)
  have d := List.nodup_range.length_le_of_subset b
  rw [List.length_range,e] at d
  exact Nat.le_antisymm (s _ w) d

theorem lower {n} (h : 4 ≤ n) :
    repeatOp PlotScale.unit (Plans.haul n) n < windows n := by
  have x := Quotes.lower h
  have y := Nat.lt_two_pow_self (n:=Quotes.cost n)
  unfold windows
  rw [sharp (by omega)]
  omega
end Loops

theorem seventiethLarge : 256 ≤ seventiethEntry :=
  Nat.le_trans sixtyNinthLarge (Nat.le_of_lt seventiethWins)

namespace PlotScale
theorem seventyFirstJump :
    repeatOp unit (Plans.haul seventiethEntry) seventiethEntry < seventyFirstEntry :=
  Loops.lower (Nat.le_trans (by decide) seventiethLarge)
end PlotScale

theorem seventyFirstWins : seventiethEntry < seventyFirstEntry := by
  have h := seventiethLarge
  have b : seventiethEntry < Plans.haul seventiethEntry := Stair.grows _ _ (by omega)
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Plans.haul seventiethEntry))
    PlotScale.seventyFirstJump

end
end TreeColors

/- ColorQueue.lean -/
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

/- Direct checks of the named entries and the complete chain. -/
namespace TreeColors.Certificate
theorem link002 : entry < secondEntry := secondWins
theorem link003 : secondEntry < thirdEntry := thirdWins
theorem chain003 : entry < thirdEntry := Nat.lt_trans link002 link003
theorem link004 : thirdEntry < fourthEntry := fourthWins
theorem chain004 : entry < fourthEntry := Nat.lt_trans chain003 link004
theorem link005 : fourthEntry < fifthEntry := fifthWins
theorem chain005 : entry < fifthEntry := Nat.lt_trans chain004 link005
theorem link006 : fifthEntry < sixthEntry := sixthWins
theorem chain006 : entry < sixthEntry := Nat.lt_trans chain005 link006
theorem link007 : sixthEntry < seventhEntry := seventhWins
theorem chain007 : entry < seventhEntry := Nat.lt_trans chain006 link007
theorem link008 : seventhEntry < eighthEntry := eighthWins
theorem chain008 : entry < eighthEntry := Nat.lt_trans chain007 link008
theorem link009 : eighthEntry < ninthEntry := ninthWins
theorem chain009 : entry < ninthEntry := Nat.lt_trans chain008 link009
theorem link010 : ninthEntry < tenthEntry := tenthWins
theorem chain010 : entry < tenthEntry := Nat.lt_trans chain009 link010
theorem link011 : tenthEntry < eleventhEntry := eleventhWins
theorem chain011 : entry < eleventhEntry := Nat.lt_trans chain010 link011
theorem link012 : eleventhEntry < twelfthEntry := twelfthWins
theorem chain012 : entry < twelfthEntry := Nat.lt_trans chain011 link012
theorem link013 : twelfthEntry < thirteenthEntry := thirteenthWins
theorem chain013 : entry < thirteenthEntry := Nat.lt_trans chain012 link013
theorem link014 : thirteenthEntry < fourteenthEntry := fourteenthWins
theorem chain014 : entry < fourteenthEntry := Nat.lt_trans chain013 link014
theorem link015 : fourteenthEntry < fifteenthEntry := fifteenthWins
theorem chain015 : entry < fifteenthEntry := Nat.lt_trans chain014 link015
theorem link016 : fifteenthEntry < sixteenthEntry := sixteenthWins
theorem chain016 : entry < sixteenthEntry := Nat.lt_trans chain015 link016
theorem link017 : sixteenthEntry < seventeenthEntry := seventeenthWins
theorem chain017 : entry < seventeenthEntry := Nat.lt_trans chain016 link017
theorem link018 : seventeenthEntry < eighteenthEntry := eighteenthWins
theorem chain018 : entry < eighteenthEntry := Nat.lt_trans chain017 link018
theorem link019 : eighteenthEntry < nineteenthEntry := nineteenthWins
theorem chain019 : entry < nineteenthEntry := Nat.lt_trans chain018 link019
theorem link020 : nineteenthEntry < twentiethEntry := twentiethWins
theorem chain020 : entry < twentiethEntry := Nat.lt_trans chain019 link020
theorem link021 : twentiethEntry < twentyFirstEntry := twentyFirstWins
theorem chain021 : entry < twentyFirstEntry := Nat.lt_trans chain020 link021
theorem link022 : twentyFirstEntry < twentySecondEntry := twentySecondWins
theorem chain022 : entry < twentySecondEntry := Nat.lt_trans chain021 link022
theorem link023 : twentySecondEntry < twentyThirdEntry := twentyThirdWins
theorem chain023 : entry < twentyThirdEntry := Nat.lt_trans chain022 link023
theorem link024 : twentyThirdEntry < twentyFourthEntry := twentyFourthWins
theorem chain024 : entry < twentyFourthEntry := Nat.lt_trans chain023 link024
theorem link025 : twentyFourthEntry < twentyFifthEntry := twentyFifthWins
theorem chain025 : entry < twentyFifthEntry := Nat.lt_trans chain024 link025
theorem link026 : twentyFifthEntry < twentySixthEntry := twentySixthWins
theorem chain026 : entry < twentySixthEntry := Nat.lt_trans chain025 link026
theorem link027 : twentySixthEntry < twentySeventhEntry := twentySeventhWins
theorem chain027 : entry < twentySeventhEntry := Nat.lt_trans chain026 link027
theorem link028 : twentySeventhEntry < twentyEighthEntry := twentyEighthWins
theorem chain028 : entry < twentyEighthEntry := Nat.lt_trans chain027 link028
theorem link029 : twentyEighthEntry < twentyNinthEntry := twentyNinthWins
theorem chain029 : entry < twentyNinthEntry := Nat.lt_trans chain028 link029
theorem link030 : twentyNinthEntry < thirtiethEntry := thirtiethWins
theorem chain030 : entry < thirtiethEntry := Nat.lt_trans chain029 link030
theorem link031 : thirtiethEntry < thirtyFirstEntry := thirtyFirstWins
theorem chain031 : entry < thirtyFirstEntry := Nat.lt_trans chain030 link031
theorem link032 : thirtyFirstEntry < thirtySecondEntry := thirtySecondWins
theorem chain032 : entry < thirtySecondEntry := Nat.lt_trans chain031 link032
theorem link033 : thirtySecondEntry < thirtyThirdEntry := thirtyThirdWins
theorem chain033 : entry < thirtyThirdEntry := Nat.lt_trans chain032 link033
theorem link034 : thirtyThirdEntry < thirtyFourthEntry := thirtyFourthWins
theorem chain034 : entry < thirtyFourthEntry := Nat.lt_trans chain033 link034
theorem link035 : thirtyFourthEntry < thirtyFifthEntry := thirtyFifthWins
theorem chain035 : entry < thirtyFifthEntry := Nat.lt_trans chain034 link035
theorem link036 : thirtyFifthEntry < thirtySixthEntry := thirtySixthWins
theorem chain036 : entry < thirtySixthEntry := Nat.lt_trans chain035 link036
theorem link037 : thirtySixthEntry < thirtySeventhEntry := thirtySeventhWins
theorem chain037 : entry < thirtySeventhEntry := Nat.lt_trans chain036 link037
theorem link038 : thirtySeventhEntry < thirtyEighthEntry := thirtyEighthWins
theorem chain038 : entry < thirtyEighthEntry := Nat.lt_trans chain037 link038
theorem link039 : thirtyEighthEntry < thirtyNinthEntry := thirtyNinthWins
theorem chain039 : entry < thirtyNinthEntry := Nat.lt_trans chain038 link039
theorem link040 : thirtyNinthEntry < fortiethEntry := fortiethWins
theorem chain040 : entry < fortiethEntry := Nat.lt_trans chain039 link040
theorem link041 : fortiethEntry < fortyFirstEntry := fortyFirstWins
theorem chain041 : entry < fortyFirstEntry := Nat.lt_trans chain040 link041
theorem link042 : fortyFirstEntry < fortySecondEntry := fortySecondWins
theorem chain042 : entry < fortySecondEntry := Nat.lt_trans chain041 link042
theorem link043 : fortySecondEntry < fortyThirdEntry := fortyThirdWins
theorem chain043 : entry < fortyThirdEntry := Nat.lt_trans chain042 link043
theorem link044 : fortyThirdEntry < fortyFourthEntry := fortyFourthWins
theorem chain044 : entry < fortyFourthEntry := Nat.lt_trans chain043 link044
theorem link045 : fortyFourthEntry < fortyFifthEntry := fortyFifthWins
theorem chain045 : entry < fortyFifthEntry := Nat.lt_trans chain044 link045
theorem link046 : fortyFifthEntry < fortySixthEntry := fortySixthWins
theorem chain046 : entry < fortySixthEntry := Nat.lt_trans chain045 link046
theorem link047 : fortySixthEntry < fortySeventhEntry := fortySeventhWins
theorem chain047 : entry < fortySeventhEntry := Nat.lt_trans chain046 link047
theorem link048 : fortySeventhEntry < fortyEighthEntry := fortyEighthWins
theorem chain048 : entry < fortyEighthEntry := Nat.lt_trans chain047 link048
theorem link049 : fortyEighthEntry < fortyNinthEntry := fortyNinthWins
theorem chain049 : entry < fortyNinthEntry := Nat.lt_trans chain048 link049
theorem link050 : fortyNinthEntry < fiftiethEntry := fiftiethWins
theorem chain050 : entry < fiftiethEntry := Nat.lt_trans chain049 link050
theorem link051 : fiftiethEntry < fiftyFirstEntry := fiftyFirstWins
theorem chain051 : entry < fiftyFirstEntry := Nat.lt_trans chain050 link051
theorem link052 : fiftyFirstEntry < fiftySecondEntry := fiftySecondWins
theorem chain052 : entry < fiftySecondEntry := Nat.lt_trans chain051 link052
theorem link053 : fiftySecondEntry < fiftyThirdEntry := fiftyThirdWins
theorem chain053 : entry < fiftyThirdEntry := Nat.lt_trans chain052 link053
theorem link054 : fiftyThirdEntry < fiftyFourthEntry := fiftyFourthWins
theorem chain054 : entry < fiftyFourthEntry := Nat.lt_trans chain053 link054
theorem link055 : fiftyFourthEntry < fiftyFifthEntry := fiftyFifthWins
theorem chain055 : entry < fiftyFifthEntry := Nat.lt_trans chain054 link055
theorem link056 : fiftyFifthEntry < fiftySixthEntry := fiftySixthWins
theorem chain056 : entry < fiftySixthEntry := Nat.lt_trans chain055 link056
theorem link057 : fiftySixthEntry < fiftySeventhEntry := fiftySeventhWins
theorem chain057 : entry < fiftySeventhEntry := Nat.lt_trans chain056 link057
theorem link058 : fiftySeventhEntry < fiftyEighthEntry := fiftyEighthWins
theorem chain058 : entry < fiftyEighthEntry := Nat.lt_trans chain057 link058
theorem link059 : fiftyEighthEntry < fiftyNinthEntry := fiftyNinthWins
theorem chain059 : entry < fiftyNinthEntry := Nat.lt_trans chain058 link059
theorem link060 : fiftyNinthEntry < sixtiethEntry := sixtiethWins
theorem chain060 : entry < sixtiethEntry := Nat.lt_trans chain059 link060
theorem link061 : sixtiethEntry < sixtyFirstEntry := sixtyFirstWins
theorem chain061 : entry < sixtyFirstEntry := Nat.lt_trans chain060 link061
theorem link062 : sixtyFirstEntry < sixtySecondEntry := sixtySecondWins
theorem chain062 : entry < sixtySecondEntry := Nat.lt_trans chain061 link062
theorem link063 : sixtySecondEntry < sixtyThirdEntry := sixtyThirdWins
theorem chain063 : entry < sixtyThirdEntry := Nat.lt_trans chain062 link063
theorem link064 : sixtyThirdEntry < sixtyFourthEntry := sixtyFourthWins
theorem chain064 : entry < sixtyFourthEntry := Nat.lt_trans chain063 link064
theorem link065 : sixtyFourthEntry < sixtyFifthEntry := sixtyFifthWins
theorem chain065 : entry < sixtyFifthEntry := Nat.lt_trans chain064 link065
theorem link066 : sixtyFifthEntry < sixtySixthEntry := sixtySixthWins
theorem chain066 : entry < sixtySixthEntry := Nat.lt_trans chain065 link066
theorem link067 : sixtySixthEntry < sixtySeventhEntry := sixtySeventhWins
theorem chain067 : entry < sixtySeventhEntry := Nat.lt_trans chain066 link067
theorem link068 : sixtySeventhEntry < sixtyEighthEntry := sixtyEighthWins
theorem chain068 : entry < sixtyEighthEntry := Nat.lt_trans chain067 link068
theorem link069 : sixtyEighthEntry < sixtyNinthEntry := sixtyNinthWins
theorem chain069 : entry < sixtyNinthEntry := Nat.lt_trans chain068 link069
theorem link070 : sixtyNinthEntry < seventiethEntry := seventiethWins
theorem chain070 : entry < seventiethEntry := Nat.lt_trans chain069 link070
theorem link071 : seventiethEntry < seventyFirstEntry := seventyFirstWins
theorem chain071 : entry < seventyFirstEntry := Nat.lt_trans chain070 link071
theorem link072 : seventyFirstEntry < seventySecondEntry := seventySecondWins
theorem chain072 : entry < seventySecondEntry := Nat.lt_trans chain071 link072
end TreeColors.Certificate
#print axioms TreeColors.secondWins
#print axioms TreeColors.dominatesLevels
#print axioms TreeColors.arrowComparison
#print axioms TreeColors.thirdWins
#print axioms TreeColors.thirdCount
#print axioms TreeColors.thirdScale
#print axioms TreeColors.towerComparison
#print axioms TreeColors.fourthEntry
#print axioms TreeColors.fourthWins
#print axioms TreeColors.compactPlay
#print axioms TreeColors.recordExact
#print axioms TreeColors.Vectors.dickson
#print axioms TreeColors.Vectors.exactRun
#print axioms TreeColors.Vectors.strategy
#print axioms TreeColors.fourthScale
#print axioms TreeColors.fifthEntry
#print axioms TreeColors.fifthWins
#print axioms TreeColors.shortestBad
#print axioms TreeColors.childrenGood
#print axioms TreeColors.Embeds.higman
#print axioms TreeColors.Words.exactRun
#print axioms TreeColors.Words.cascadeBound
#print axioms TreeColors.Words.extendsVector
#print axioms TreeColors.sixthEntry
#print axioms TreeColors.sixthWins
#print axioms TreeColors.pack
#print axioms TreeColors.Garden.kruskal
#print axioms TreeColors.Garden.exactRun
#print axioms TreeColors.Garden.tags
#print axioms TreeColors.Garden.packedBound
#print axioms TreeColors.Garden.aboveWords
#print axioms TreeColors.seventhEntry
#print axioms TreeColors.seventhWins
#print axioms TreeColors.Ramsey.infinite
#print axioms TreeColors.Ramsey.exactRun
#print axioms TreeColors.Ramsey.fromVector
#print axioms TreeColors.seventhScale
#print axioms TreeColors.PlotScale.secondJump
#print axioms TreeColors.PlotScale.thirdJump
#print axioms TreeColors.PlotScale.fourthJump
#print axioms TreeColors.PlotScale.fifthJump
#print axioms TreeColors.PlotScale.sixthJump
#print axioms TreeColors.PlotScale.seventhJump
#print axioms TreeColors.eighthEntry
#print axioms TreeColors.eighthWins
#print axioms TreeColors.Machine.unique
#print axioms TreeColors.Machine.bestSpec
#print axioms TreeColors.Machine.escapes
#print axioms TreeColors.Machine.exactSize
#print axioms TreeColors.Machine.rankRun
#print axioms TreeColors.Machine.outerRun
#print axioms TreeColors.Machine.demonstration
#print axioms TreeColors.PlotScale.eighthJump
#print axioms TreeColors.ninthEntry
#print axioms TreeColors.ninthWins
#print axioms TreeColors.Query.sensitive
#print axioms TreeColors.Query.uniform
#print axioms TreeColors.Query.attainable
#print axioms TreeColors.Scan.exactBest
#print axioms TreeColors.Scan.finiteDepth
#print axioms TreeColors.Scan.window
#print axioms TreeColors.Scan.optimalOR
#print axioms TreeColors.Scan.lower
#print axioms TreeColors.PlotScale.ninthJump
#print axioms TreeColors.tenthEntry
#print axioms TreeColors.tenthWins
#print axioms TreeColors.Hydra.termination
#print axioms TreeColors.Hydra.exactStop
#print axioms TreeColors.Hydra.strategy
#print axioms TreeColors.Hydra.atSummit
#print axioms TreeColors.Hydra.longBattle
#print axioms TreeColors.PlotScale.tenthJump
#print axioms TreeColors.eleventhEntry
#print axioms TreeColors.eleventhWins
#print axioms TreeColors.Rewrite.noShortcut
#print axioms TreeColors.Rewrite.exactDistance
#print axioms TreeColors.Rewrite.forced
#print axioms TreeColors.Rewrite.execute
#print axioms TreeColors.Rewrite.long
#print axioms TreeColors.PlotScale.eleventhJump
#print axioms TreeColors.twelfthEntry
#print axioms TreeColors.twelfthWins
#print axioms TreeColors.Table.rigid
#print axioms TreeColors.Table.sound
#print axioms TreeColors.Table.cardinal
#print axioms TreeColors.Table.forcedSize
#print axioms TreeColors.Table.fixed
#print axioms TreeColors.Table.existsModel
#print axioms TreeColors.Table.bound
#print axioms TreeColors.PlotScale.twelfthJump
#print axioms TreeColors.thirteenthEntry
#print axioms TreeColors.thirteenthWins
#print axioms TreeColors.Maximal.maximal
#print axioms TreeColors.Blocks.extend
#print axioms TreeColors.Blocks.idempotent
#print axioms TreeColors.Blocks.serves
#print axioms TreeColors.Blocks.infinite
#print axioms TreeColors.Blocks.exactRun
#print axioms TreeColors.Blocks.fromRamsey
#print axioms TreeColors.PlotScale.thirteenthJump
#print axioms TreeColors.fourteenthEntry
#print axioms TreeColors.fourteenthWins
#print axioms TreeColors.Duet.attained
#print axioms TreeColors.Duet.Engine.size
#print axioms TreeColors.Duet.Engine.unique
#print axioms TreeColors.Duet.Engine.terminal
#print axioms TreeColors.Duet.Engine.play
#print axioms TreeColors.Duet.Engine.dominates
#print axioms TreeColors.Duet.Engine.lower
#print axioms TreeColors.PlotScale.fourteenthJump
#print axioms TreeColors.fifteenthEntry
#print axioms TreeColors.fifteenthWins
#print axioms TreeColors.Radix.represent
#print axioms TreeColors.Radix.unique
#print axioms TreeColors.Radix.raise
#print axioms TreeColors.Radix.respect
#print axioms TreeColors.Radix.stops
#print axioms TreeColors.Radix.ended
#print axioms TreeColors.Radix.superadd
#print axioms TreeColors.Radix.buysPow
#print axioms TreeColors.Radix.oneBig
#print axioms TreeColors.Radix.paysGroup
#print axioms TreeColors.Radix.lower
#print axioms TreeColors.PlotScale.fifteenthJump
#print axioms TreeColors.sixteenthEntry
#print axioms TreeColors.sixteenthWins
#print axioms TreeColors.Calculus.saturated
#print axioms TreeColors.Calculus.strong
#print axioms TreeColors.Calculus.attained
#print axioms TreeColors.Calculus.iterate
#print axioms TreeColors.Calculus.arrowWorks
#print axioms TreeColors.Calculus.exactClock
#print axioms TreeColors.Calculus.budget
#print axioms TreeColors.Calculus.timerRun
#print axioms TreeColors.Calculus.lower
#print axioms TreeColors.PlotScale.sixteenthJump
#print axioms TreeColors.seventeenthEntry
#print axioms TreeColors.seventeenthWins
#print axioms TreeColors.Census.exactCount
#print axioms TreeColors.Census.more
#print axioms TreeColors.Reactor.finite
#print axioms TreeColors.Reactor.well
#print axioms TreeColors.Reactor.stops
#print axioms TreeColors.Reactor.full
#print axioms TreeColors.Reactor.output
#print axioms TreeColors.Reactor.lower
#print axioms TreeColors.PlotScale.seventeenthJump
#print axioms TreeColors.eighteenthEntry
#print axioms TreeColors.eighteenthWins
#print axioms TreeColors.Alphabet.pairLine
#print axioms TreeColors.Alphabet.amplify
#print axioms TreeColors.Alphabet.hj
#print axioms TreeColors.Alphabet.multidimensional
#print axioms TreeColors.Alphabet.rich
#print axioms TreeColors.Alphabet.infinite
#print axioms TreeColors.Alphabet.exactRun
#print axioms TreeColors.Alphabet.extend
#print axioms TreeColors.Alphabet.fromRamsey
#print axioms TreeColors.PlotScale.eighteenthJump
#print axioms TreeColors.nineteenthEntry
#print axioms TreeColors.nineteenthWins
#print axioms TreeColors.Lot.product
#print axioms TreeColors.Lot.missed
#print axioms TreeColors.Lot.half
#print axioms TreeColors.Lot.required
#print axioms TreeColors.Suite.universal
#print axioms TreeColors.Suite.success
#print axioms TreeColors.Suite.rare
#print axioms TreeColors.Suite.need
#print axioms TreeColors.Suite.lower
#print axioms TreeColors.PlotScale.nineteenthJump
#print axioms TreeColors.twentiethEntry
#print axioms TreeColors.twentiethWins
#print axioms TreeColors.Ideals.well
#print axioms TreeColors.Ideals.shifted
#print axioms TreeColors.Ideals.cancel
#print axioms TreeColors.Ideals.incompatible
#print axioms TreeColors.Ideals.stabilizes
#print axioms TreeColors.Ideals.finiteBasis
#print axioms TreeColors.Ideals.exactRun
#print axioms TreeColors.Ideals.fromVectors
#print axioms TreeColors.PlotScale.twentiethJump
#print axioms TreeColors.twentyFirstEntry
#print axioms TreeColors.twentyFirstWins
#print axioms TreeColors.Wire.sendAll
#print axioms TreeColors.Wire.best
#print axioms TreeColors.Wire.allVotes
#print axioms TreeColors.Wire.convex
#print axioms TreeColors.Wire.index
#print axioms TreeColors.Wire.cost
#print axioms TreeColors.Wire.lower
#print axioms TreeColors.PlotScale.twentyFirstJump
#print axioms TreeColors.twentySecondEntry
#print axioms TreeColors.twentySecondWins
#print axioms TreeColors.Stair.outside
#print axioms TreeColors.Stair.maclagan
#print axioms TreeColors.Stair.exactRun
#print axioms TreeColors.Stair.three
#print axioms TreeColors.Stair.amplify
#print axioms TreeColors.Stair.dominate
#print axioms TreeColors.Stair.lower
#print axioms TreeColors.PlotScale.twentySecondJump
#print axioms TreeColors.twentyThirdEntry
#print axioms TreeColors.twentyThirdWins
#print axioms TreeColors.MatchBox.attained
#print axioms TreeColors.MatchBox.budget
#print axioms TreeColors.MatchBox.simulate
#print axioms TreeColors.MatchBox.allLines
#print axioms TreeColors.MatchBox.sound
#print axioms TreeColors.MatchBox.complete
#print axioms TreeColors.MatchBox.reduction
#print axioms TreeColors.PlotScale.twentyThirdJump
#print axioms TreeColors.twentyFourthEntry
#print axioms TreeColors.twentyFourthWins
#print axioms TreeColors.Vanish.attained
#print axioms TreeColors.Vanish.unique
#print axioms TreeColors.Vanish.budget
#print axioms TreeColors.Vanish.kill
#print axioms TreeColors.Vanish.survive
#print axioms TreeColors.Vanish.decode
#print axioms TreeColors.Vanish.exactCost
#print axioms TreeColors.Vanish.reduction
#print axioms TreeColors.PlotScale.twentyFourthJump
#print axioms TreeColors.twentyFifthEntry
#print axioms TreeColors.twentyFifthWins
#print axioms TreeColors.Mix.finite
#print axioms TreeColors.Mix.positive
#print axioms TreeColors.Mix.contract
#print axioms TreeColors.Mix.fair
#print axioms TreeColors.Mix.conjugate
#print axioms TreeColors.Mix.exactMix
#print axioms TreeColors.Mix.schedule
#print axioms TreeColors.Mix.attained
#print axioms TreeColors.Mix.lower
#print axioms TreeColors.PlotScale.twentyFifthJump
#print axioms TreeColors.twentySixthEntry
#print axioms TreeColors.twentySixthWins
#print axioms TreeColors.Orders.ordered
#print axioms TreeColors.Orders.exactRun
#print axioms TreeColors.Orders.aligned
#print axioms TreeColors.Orders.avoids
#print axioms TreeColors.Orders.forces
#print axioms TreeColors.Orders.below
#print axioms TreeColors.Orders.ranks
#print axioms TreeColors.Orders.packed
#print axioms TreeColors.Orders.lower
#print axioms TreeColors.PlotScale.twentySixthJump
#print axioms TreeColors.twentySeventhEntry
#print axioms TreeColors.twentySeventhWins
#print axioms TreeColors.KeySet.thin
#print axioms TreeColors.KeySet.oneChange
#print axioms TreeColors.KeySet.forced
#print axioms TreeColors.KeySet.criterion
#print axioms TreeColors.KeySet.erdosRado
#print axioms TreeColors.KeySet.renamed
#print axioms TreeColors.KeySet.exactRun
#print axioms TreeColors.KeySet.embeds
#print axioms TreeColors.KeySet.lower
#print axioms TreeColors.PlotScale.twentySeventhJump
#print axioms TreeColors.twentyEighthEntry
#print axioms TreeColors.twentyEighthWins
#print axioms TreeColors.Front.infinite
#print axioms TreeColors.Front.exactRun
#print axioms TreeColors.Front.first
#print axioms TreeColors.Front.second
#print axioms TreeColors.Front.compare
#print axioms TreeColors.Front.high
#print axioms TreeColors.Front.gainFormula
#print axioms TreeColors.Front.lower
#print axioms TreeColors.PlotScale.twentyEighthJump
#print axioms TreeColors.twentyNinthEntry
#print axioms TreeColors.twentyNinthWins
#print axioms TreeColors.Ratio.attained
#print axioms TreeColors.Ratio.relativelyPrime
#print axioms TreeColors.Ratio.budget
#print axioms TreeColors.Ratio.pushStep
#print axioms TreeColors.Ratio.quitStep
#print axioms TreeColors.Ratio.handles
#print axioms TreeColors.Ratio.terminal
#print axioms TreeColors.Ratio.resolve
#print axioms TreeColors.Ratio.lower
#print axioms TreeColors.PlotScale.twentyNinthJump
#print axioms TreeColors.thirtiethEntry
#print axioms TreeColors.thirtiethWins
#print axioms TreeColors.Cells.attained
#print axioms TreeColors.Cells.ruleOK
#print axioms TreeColors.Cells.pulse
#print axioms TreeColors.Cells.returns
#print axioms TreeColors.Cells.erase
#print axioms TreeColors.Cells.duration
#print axioms TreeColors.Cells.fast
#print axioms TreeColors.Cells.lower
#print axioms TreeColors.PlotScale.thirtiethJump
#print axioms TreeColors.thirtyFirstEntry
#print axioms TreeColors.thirtyFirstWins
#print axioms TreeColors.Mosaic.attained
#print axioms TreeColors.Mosaic.period
#print axioms TreeColors.Mosaic.wide
#print axioms TreeColors.Mosaic.column
#print axioms TreeColors.Mosaic.overlaps
#print axioms TreeColors.Mosaic.decoded
#print axioms TreeColors.Mosaic.replay
#print axioms TreeColors.Mosaic.history
#print axioms TreeColors.Mosaic.existsGrid
#print axioms TreeColors.Mosaic.lower
#print axioms TreeColors.PlotScale.thirtyFirstJump
#print axioms TreeColors.thirtySecondEntry
#print axioms TreeColors.thirtySecondWins
#print axioms TreeColors.Stone.extend
#print axioms TreeColors.Stone.smallest
#print axioms TreeColors.Stone.Compact.translate
#print axioms TreeColors.Stone.idempotent
#print axioms TreeColors.Stone.absorb
#print axioms TreeColors.Grove.branch
#print axioms TreeColors.Grove.infinite
#print axioms TreeColors.Grove.exactRun
#print axioms TreeColors.Grove.long
#print axioms TreeColors.Grove.lower
#print axioms TreeColors.PlotScale.thirtySecondJump
#print axioms TreeColors.thirtyThirdEntry
#print axioms TreeColors.thirtyThirdWins
#print axioms TreeColors.Dual.Partition.merge
#print axioms TreeColors.Dual.realize
#print axioms TreeColors.Dual.weave
#print axioms TreeColors.Dual.smooth
#print axioms TreeColors.Dual.advance
#print axioms TreeColors.Dual.fuse
#print axioms TreeColors.Dual.infinite
#print axioms TreeColors.Dual.exactRun
#print axioms TreeColors.Dual.chooseCuts
#print axioms TreeColors.Dual.fromRamsey
#print axioms TreeColors.Dual.lower
#print axioms TreeColors.PlotScale.thirtyThirdJump
#print axioms TreeColors.thirtyFourthEntry
#print axioms TreeColors.thirtyFourthWins
#print axioms TreeColors.Binary.single
#print axioms TreeColors.Binary.opens
#print axioms TreeColors.Binary.complete
#print axioms TreeColors.Binary.rigid
#print axioms TreeColors.Binary.geometric
#print axioms TreeColors.Binary.exactRun
#print axioms TreeColors.Binary.selectRows
#print axioms TreeColors.Binary.same
#print axioms TreeColors.Binary.fromRamsey
#print axioms TreeColors.Binary.lower
#print axioms TreeColors.PlotScale.thirtyFourthJump
#print axioms TreeColors.thirtyFifthEntry
#print axioms TreeColors.thirtyFifthWins
#print axioms TreeColors.Pipeline.readExpr
#print axioms TreeColors.Pipeline.decode
#print axioms TreeColors.Pipeline.unambiguous
#print axioms TreeColors.Pipeline.prefixCount
#print axioms TreeColors.Pipeline.upper
#print axioms TreeColors.Pipeline.exactQuantile
#print axioms TreeColors.Pipeline.charged
#print axioms TreeColors.Pipeline.sizePipeline
#print axioms TreeColors.Pipeline.compute
#print axioms TreeColors.Pipeline.deep
#print axioms TreeColors.Pipeline.lower
#print axioms TreeColors.PlotScale.thirtyFifthJump
#print axioms TreeColors.thirtySixthEntry
#print axioms TreeColors.thirtySixthWins
#print axioms TreeColors.Threshold.represent
#print axioms TreeColors.Threshold.exactRun
#print axioms TreeColors.Threshold.Poly.drop
#print axioms TreeColors.Threshold.necessary
#print axioms TreeColors.Threshold.exactParity
#print axioms TreeColors.Threshold.fits
#print axioms TreeColors.Threshold.oddRun
#print axioms TreeColors.Threshold.countdown
#print axioms TreeColors.Threshold.reads
#print axioms TreeColors.Threshold.depth
#print axioms TreeColors.Threshold.lower
#print axioms TreeColors.PlotScale.thirtySixthJump
#print axioms TreeColors.thirtySeventhEntry
#print axioms TreeColors.thirtySeventhWins
#print axioms TreeColors.Abelian.lift
#print axioms TreeColors.Abelian.exactRun
#print axioms TreeColors.Abelian.casesSpecial
#print axioms TreeColors.Abelian.preserve
#print axioms TreeColors.Abelian.number
#print axioms TreeColors.Abelian.enumerates
#print axioms TreeColors.Abelian.obstruct
#print axioms TreeColors.Abelian.play
#print axioms TreeColors.Abelian.length
#print axioms TreeColors.Abelian.lower
#print axioms TreeColors.PlotScale.thirtySeventhJump
#print axioms TreeColors.thirtyEighthEntry
#print axioms TreeColors.thirtyEighthWins
#print axioms TreeColors.Dyadic.current
#print axioms TreeColors.Dyadic.growth
#print axioms TreeColors.Dyadic.reduced
#print axioms TreeColors.Dyadic.nested
#print axioms TreeColors.Dyadic.attained
#print axioms TreeColors.Dyadic.incompatible
#print axioms TreeColors.Dyadic.separates
#print axioms TreeColors.Dyadic.firstCrossing
#print axioms TreeColors.Dyadic.delay
#print axioms TreeColors.Dyadic.lower
#print axioms TreeColors.Dyadic.refines
#print axioms TreeColors.Dyadic.test
#print axioms TreeColors.PlotScale.thirtyEighthJump
#print axioms TreeColors.thirtyNinthEntry
#print axioms TreeColors.thirtyNinthWins
#print axioms TreeColors.Series.gaps
#print axioms TreeColors.Series.noWays
#print axioms TreeColors.Series.leading
#print axioms TreeColors.Series.empty
#print axioms TreeColors.Series.distinct
#print axioms TreeColors.Series.detects
#print axioms TreeColors.Series.ceiling
#print axioms TreeColors.Series.exampleOrder
#print axioms TreeColors.Series.strongest
#print axioms TreeColors.Series.transcendence
#print axioms TreeColors.Series.lower
#print axioms TreeColors.PlotScale.thirtyNinthJump
#print axioms TreeColors.fortiethEntry
#print axioms TreeColors.fortiethWins
#print axioms TreeColors.Modes.optimum
#print axioms TreeColors.Modes.Span.project
#print axioms TreeColors.Modes.trim
#print axioms TreeColors.Modes.rowBound
#print axioms TreeColors.Modes.captured
#print axioms TreeColors.Modes.fraction
#print axioms TreeColors.Modes.error
#print axioms TreeColors.Modes.block
#print axioms TreeColors.Modes.walsh
#print axioms TreeColors.Modes.economical
#print axioms TreeColors.Modes.parityCost
#print axioms TreeColors.Modes.barrier
#print axioms TreeColors.PlotScale.fortiethJump
#print axioms TreeColors.fortyFirstEntry
#print axioms TreeColors.fortyFirstWins
#print axioms TreeColors.Stacks.lift
#print axioms TreeColors.Stacks.lifted
#print axioms TreeColors.Stacks.next
#print axioms TreeColors.Stacks.rule
#print axioms TreeColors.Stacks.slides
#print axioms TreeColors.Stacks.distribute
#print axioms TreeColors.Stacks.infinite
#print axioms TreeColors.FiniteDye.eventual
#print axioms TreeColors.Stacks.exactRun
#print axioms TreeColors.Stacks.single
#print axioms TreeColors.Stacks.extent
#print axioms TreeColors.Stacks.jump
#print axioms TreeColors.Stacks.lower
#print axioms TreeColors.PlotScale.fortyFirstJump
#print axioms TreeColors.fortySecondEntry
#print axioms TreeColors.fortySecondWins
#print axioms TreeColors.Relabel.mainTerm
#print axioms TreeColors.Relabel.subsequence
#print axioms TreeColors.Relabel.separate
#print axioms TreeColors.Relabel.stops
#print axioms TreeColors.Relabel.finiteBasis
#print axioms TreeColors.Relabel.exactRun
#print axioms TreeColors.Relabel.increases
#print axioms TreeColors.Relabel.inherited
#print axioms TreeColors.Relabel.fromRanks
#print axioms TreeColors.Relabel.lower
#print axioms TreeColors.PlotScale.fortySecondJump
#print axioms TreeColors.fortyThirdEntry
#print axioms TreeColors.fortyThirdWins
#print axioms TreeColors.Identity.telescope
#print axioms TreeColors.Identity.exactWidth
#print axioms TreeColors.Identity.equivalence
#print axioms TreeColors.Identity.directed
#print axioms TreeColors.Identity.toll
#print axioms TreeColors.Identity.deterministic
#print axioms TreeColors.Identity.budget
#print axioms TreeColors.Identity.full
#print axioms TreeColors.Identity.erase
#print axioms TreeColors.Identity.invoice
#print axioms TreeColors.Identity.lower
#print axioms TreeColors.PlotScale.fortyThirdJump
#print axioms TreeColors.fortyFourthEntry
#print axioms TreeColors.fortyFourthWins
#print axioms TreeColors.Intervals.lengths
#print axioms TreeColors.Intervals.common
#print axioms TreeColors.Intervals.upper
#print axioms TreeColors.Intervals.optimum
#print axioms TreeColors.Intervals.partition
#print axioms TreeColors.Intervals.threshold
#print axioms TreeColors.Intervals.snoc
#print axioms TreeColors.Intervals.exponential
#print axioms TreeColors.Intervals.obstruction
#print axioms TreeColors.Intervals.lower
#print axioms TreeColors.PlotScale.fortyFourthJump
#print axioms TreeColors.fortyFifthEntry
#print axioms TreeColors.fortyFifthWins
#print axioms TreeColors.Receipts.trivialCover
#print axioms TreeColors.Receipts.optimum
#print axioms TreeColors.Receipts.both
#print axioms TreeColors.Receipts.split
#print axioms TreeColors.Receipts.capacity
#print axioms TreeColors.Receipts.ratio
#print axioms TreeColors.Receipts.manyNeeded
#print axioms TreeColors.Receipts.bill
#print axioms TreeColors.Receipts.ample
#print axioms TreeColors.Receipts.immense
#print axioms TreeColors.Receipts.bits
#print axioms TreeColors.fortyFifthBits
#print axioms TreeColors.PlotScale.fortyFifthJump
#print axioms TreeColors.fortySixthEntry
#print axioms TreeColors.fortySixthWins
#print axioms TreeColors.Sand.stable
#print axioms TreeColors.Sand.room
#print axioms TreeColors.Sand.preserve
#print axioms TreeColors.Sand.tick
#print axioms TreeColors.Sand.done
#print axioms TreeColors.Sand.achieved
#print axioms TreeColors.Sand.slope
#print axioms TreeColors.Sand.exactCenter
#print axioms TreeColors.Sand.finalLog
#print axioms TreeColors.Sand.count
#print axioms TreeColors.Sand.least
#print axioms TreeColors.Sand.guarantee
#print axioms TreeColors.Sand.lower
#print axioms TreeColors.PlotScale.fortySixthJump
#print axioms TreeColors.fortySeventhEntry
#print axioms TreeColors.fortySeventhWins
#print axioms TreeColors.Dial.packed
#print axioms TreeColors.Dial.half
#print axioms TreeColors.Dial.smaller
#print axioms TreeColors.Dial.silence
#print axioms TreeColors.Dial.addition
#print axioms TreeColors.Dial.doubled
#print axioms TreeColors.Dial.lift
#print axioms TreeColors.Dial.sharp
#print axioms TreeColors.Dial.cancel
#print axioms TreeColors.Dial.first
#print axioms TreeColors.Dial.formula
#print axioms TreeColors.Dial.span
#print axioms TreeColors.Dial.great
#print axioms TreeColors.PlotScale.fortySeventhJump
#print axioms TreeColors.fortyEighthEntry
#print axioms TreeColors.fortyEighthWins
#print axioms TreeColors.Partite.relation
#print axioms TreeColors.Partite.link
#print axioms TreeColors.Partite.one
#print axioms TreeColors.Partite.allPairs
#print axioms TreeColors.Partite.initial
#print axioms TreeColors.Partite.sufficient
#print axioms TreeColors.Partite.least
#print axioms TreeColors.Partite.complete
#print axioms TreeColors.Partite.lower
#print axioms TreeColors.Partite.crossing
#print axioms TreeColors.Partite.perPart
#print axioms TreeColors.Partite.product
#print axioms TreeColors.PlotScale.fortyEighthJump
#print axioms TreeColors.fortyNinthEntry
#print axioms TreeColors.fortyNinthWins
#print axioms TreeColors.Capital.localBound
#print axioms TreeColors.Capital.block
#print axioms TreeColors.Capital.charge
#print axioms TreeColors.Capital.mean
#print axioms TreeColors.Capital.tight
#print axioms TreeColors.Capital.certain
#print axioms TreeColors.Capital.play
#print axioms TreeColors.Capital.burn
#print axioms TreeColors.Capital.alive
#print axioms TreeColors.Capital.massBound
#print axioms TreeColors.Capital.secured
#print axioms TreeColors.Capital.monotone
#print axioms TreeColors.Capital.attained
#print axioms TreeColors.Capital.upper
#print axioms TreeColors.Capital.overlap
#print axioms TreeColors.Capital.bracket
#print axioms TreeColors.Capital.forced
#print axioms TreeColors.PlotScale.fortyNinthJump
#print axioms TreeColors.fiftiethEntry
#print axioms TreeColors.fiftiethWins
#print axioms TreeColors.PET.origin
#print axioms TreeColors.PET.higher
#print axioms TreeColors.PET.monomial
#print axioms TreeColors.PET.retain
#print axioms TreeColors.PET.strip
#print axioms TreeColors.PET.principle
#print axioms TreeColors.PET.table
#print axioms TreeColors.PET.focus
#print axioms TreeColors.PET.key
#print axioms TreeColors.PET.powers
#print axioms TreeColors.Powers.recurrence
#print axioms TreeColors.Powers.rich
#print axioms TreeColors.Powers.infinite
#print axioms TreeColors.Powers.uniform
#print axioms TreeColors.Powers.least
#print axioms TreeColors.Powers.obstruction
#print axioms TreeColors.Powers.lower
#print axioms TreeColors.PlotScale.fiftiethJump
#print axioms TreeColors.fiftyFirstEntry
#print axioms TreeColors.fiftyFirstWins
#print axioms TreeColors.Sensors.visible
#print axioms TreeColors.Sensors.residue
#print axioms TreeColors.Sensors.apart
#print axioms TreeColors.Sensors.begins
#print axioms TreeColors.Sensors.dist
#print axioms TreeColors.Sensors.enough
#print axioms TreeColors.Sensors.line
#print axioms TreeColors.Sensors.budget
#print axioms TreeColors.Sensors.diagonal
#print axioms TreeColors.Sensors.necessary
#print axioms TreeColors.Sensors.sharp
#print axioms TreeColors.Sensors.rigid
#print axioms TreeColors.Sensors.huge
#print axioms TreeColors.PlotScale.fiftyFirstJump
#print axioms TreeColors.fiftySecondEntry
#print axioms TreeColors.fiftySecondWins
#print axioms TreeColors.Plans.inevitable
#print axioms TreeColors.Plans.naturals
#print axioms TreeColors.Plans.tagged
#print axioms TreeColors.Plans.point
#print axioms TreeColors.Plans.lift
#print axioms TreeColors.Plans.arrays
#print axioms TreeColors.Plans.optimum
#print axioms TreeColors.Plans.fork
#print axioms TreeColors.Plans.reflect
#print axioms TreeColors.Plans.test
#print axioms TreeColors.Plans.payload
#print axioms TreeColors.Plans.lower
#print axioms TreeColors.PlotScale.fiftySecondJump
#print axioms TreeColors.fiftyThirdEntry
#print axioms TreeColors.fiftyThirdWins
#print axioms TreeColors.Reset.long
#print axioms TreeColors.Reset.final
#print axioms TreeColors.Reset.vanish
#print axioms TreeColors.Reset.binary
#print axioms TreeColors.Reset.fixed
#print axioms TreeColors.Reset.odd
#print axioms TreeColors.Reset.lengthBound
#print axioms TreeColors.Reset.exactTime
#print axioms TreeColors.Reset.sharp
#print axioms TreeColors.Reset.ample
#print axioms TreeColors.Reset.lower
#print axioms TreeColors.PlotScale.fiftyThirdJump
#print axioms TreeColors.fiftyFourthEntry
#print axioms TreeColors.fiftyFourthWins
#print axioms TreeColors.Chorus.cycle
#print axioms TreeColors.Chorus.short
#print axioms TreeColors.Chorus.bound
#print axioms TreeColors.Chorus.addOne
#print axioms TreeColors.Chorus.next
#print axioms TreeColors.Chorus.minimal
#print axioms TreeColors.Chorus.possible
#print axioms TreeColors.Chorus.sharp
#print axioms TreeColors.Chorus.lower
#print axioms TreeColors.PlotScale.fiftyFourthJump
#print axioms TreeColors.fiftyFifthEntry
#print axioms TreeColors.fiftyFifthWins
#print axioms TreeColors.Revision.determinate
#print axioms TreeColors.Revision.charge
#print axioms TreeColors.Revision.settles
#print axioms TreeColors.Revision.ceiling
#print axioms TreeColors.Revision.economical
#print axioms TreeColors.Revision.force
#print axioms TreeColors.Revision.necessary
#print axioms TreeColors.Revision.realize
#print axioms TreeColors.Revision.optimal
#print axioms TreeColors.Revision.lower
#print axioms TreeColors.PlotScale.fiftyFifthJump
#print axioms TreeColors.fiftySixthEntry
#print axioms TreeColors.fiftySixthWins
#print axioms TreeColors.Register.translate
#print axioms TreeColors.Register.chinese
#print axioms TreeColors.Register.encode
#print axioms TreeColors.Register.capture
#print axioms TreeColors.Register.localRule
#print axioms TreeColors.Register.build
#print axioms TreeColors.Register.existsCode
#print axioms TreeColors.Register.inspect
#print axioms TreeColors.Register.lower
#print axioms TreeColors.PlotScale.fiftySixthJump
#print axioms TreeColors.fiftySeventhEntry
#print axioms TreeColors.fiftySeventhWins
#print axioms TreeColors.Octahedron.twice
#print axioms TreeColors.Octahedron.chainMap
#print axioms TreeColors.Octahedron.support
#print axioms TreeColors.Octahedron.distinct
#print axioms TreeColors.Octahedron.antipodal
#print axioms TreeColors.Octahedron.closed
#print axioms TreeColors.Octahedron.degree
#print axioms TreeColors.Octahedron.tucker
#print axioms TreeColors.Channels.rule
#print axioms TreeColors.Channels.lower
#print axioms TreeColors.Channels.achieves
#print axioms TreeColors.Channels.exactCount
#print axioms TreeColors.Channels.many
#print axioms TreeColors.PlotScale.fiftySeventhJump
#print axioms TreeColors.fiftyEighthEntry
#print axioms TreeColors.fiftyEighthWins
#print axioms TreeColors.Bid.forget
#print axioms TreeColors.Bid.universal
#print axioms TreeColors.Bid.replace
#print axioms TreeColors.Bid.strategies
#print axioms TreeColors.Bid.defense
#print axioms TreeColors.Bid.ceiling
#print axioms TreeColors.Bid.cheap
#print axioms TreeColors.Bid.check
#print axioms TreeColors.Bid.delay
#print axioms TreeColors.Bid.tick
#print axioms TreeColors.Bid.precise
#print axioms TreeColors.Bid.unbounded
#print axioms TreeColors.Bid.price
#print axioms TreeColors.Bid.lower
#print axioms TreeColors.PlotScale.fiftyEighthJump
#print axioms TreeColors.fiftyNinthEntry
#print axioms TreeColors.fiftyNinthWins
#print axioms TreeColors.Incidence.force
#print axioms TreeColors.Incidence.best
#print axioms TreeColors.Incidence.ports
#print axioms TreeColors.Incidence.onto
#print axioms TreeColors.Incidence.reflect
#print axioms TreeColors.Incidence.fixed
#print axioms TreeColors.Incidence.anchor
#print axioms TreeColors.Incidence.dataCell
#print axioms TreeColors.Incidence.packed
#print axioms TreeColors.Incidence.payload
#print axioms TreeColors.Incidence.extra
#print axioms TreeColors.Incidence.lower
#print axioms TreeColors.PlotScale.fiftyNinthJump
#print axioms TreeColors.sixtiethEntry
#print axioms TreeColors.sixtiethWins
#print axioms TreeColors.OpenSet.fusion
#print axioms TreeColors.OpenSet.large
#print axioms TreeColors.OpenSet.yes
#print axioms TreeColors.OpenSet.no
#print axioms TreeColors.OpenSet.galvin
#print axioms TreeColors.Beacons.visible
#print axioms TreeColors.Beacons.first
#print axioms TreeColors.Beacons.forced
#print axioms TreeColors.Beacons.detects
#print axioms TreeColors.Beacons.fast
#print axioms TreeColors.Beacons.lower
#print axioms TreeColors.PlotScale.sixtiethJump
#print axioms TreeColors.sixtyFirstEntry
#print axioms TreeColors.sixtyFirstWins
#print axioms TreeColors.Dice.fair
#print axioms TreeColors.Dice.nonsingular
#print axioms TreeColors.Dice.top
#print axioms TreeColors.Dice.product
#print axioms TreeColors.Dice.roots
#print axioms TreeColors.Dice.triangle
#print axioms TreeColors.Dice.count
#print axioms TreeColors.Dice.oneDim
#print axioms TreeColors.Dice.multiples
#print axioms TreeColors.Dice.best
#print axioms TreeColors.Dice.lower
#print axioms TreeColors.PlotScale.sixtyFirstJump
#print axioms TreeColors.sixtySecondEntry
#print axioms TreeColors.sixtySecondWins
#print axioms TreeColors.Lamps.inject
#print axioms TreeColors.Lamps.undo
#print axioms TreeColors.Lamps.redo
#print axioms TreeColors.Lamps.cancel
#print axioms TreeColors.Lamps.restore
#print axioms TreeColors.Lamps.attain
#print axioms TreeColors.Lamps.unitCost
#print axioms TreeColors.Lamps.trip
#print axioms TreeColors.Lamps.optimal
#print axioms TreeColors.Lamps.plain
#print axioms TreeColors.Lamps.advance
#print axioms TreeColors.Lamps.valid
#print axioms TreeColors.Lamps.sharp
#print axioms TreeColors.Lamps.dominates
#print axioms TreeColors.Lamps.lower
#print axioms TreeColors.PlotScale.sixtySecondJump
#print axioms TreeColors.sixtyThirdEntry
#print axioms TreeColors.sixtyThirdWins
#print axioms TreeColors.PrefixOrder.normal
#print axioms TreeColors.PrefixOrder.square
#print axioms TreeColors.PrefixOrder.odd
#print axioms TreeColors.PrefixOrder.halves
#print axioms TreeColors.PrefixOrder.power
#print axioms TreeColors.PrefixOrder.bounded
#print axioms TreeColors.PrefixOrder.pairs
#print axioms TreeColors.PrefixOrder.exactOrder
#print axioms TreeColors.PrefixOrder.gates
#print axioms TreeColors.PrefixOrder.high
#print axioms TreeColors.PrefixOrder.attained
#print axioms TreeColors.PrefixOrder.form
#print axioms TreeColors.PrefixOrder.lower
#print axioms TreeColors.PlotScale.sixtyThirdJump
#print axioms TreeColors.sixtyFourthEntry
#print axioms TreeColors.sixtyFourthWins
#print axioms TreeColors.Boundary.ordered
#print axioms TreeColors.Boundary.merge
#print axioms TreeColors.Boundary.boundary
#print axioms TreeColors.Boundary.lowerBound
#print axioms TreeColors.Boundary.price
#print axioms TreeColors.Boundary.envelope
#print axioms TreeColors.Boundary.shaped
#print axioms TreeColors.Boundary.equal
#print axioms TreeColors.Boundary.saturated
#print axioms TreeColors.Boundary.slice
#print axioms TreeColors.Boundary.sharp
#print axioms TreeColors.PlotScale.sixtyFourthJump
#print axioms TreeColors.sixtyFifthEntry
#print axioms TreeColors.sixtyFifthWins
#print axioms TreeColors.Signals.unique
#print axioms TreeColors.Signals.bounded
#print axioms TreeColors.Signals.attained
#print axioms TreeColors.Signals.charge
#print axioms TreeColors.Signals.replaceRun
#print axioms TreeColors.Signals.shift
#print axioms TreeColors.Signals.next
#print axioms TreeColors.Signals.escapes
#print axioms TreeColors.Signals.freeze
#print axioms TreeColors.Signals.pulse
#print axioms TreeColors.Signals.jump
#print axioms TreeColors.Signals.above
#print axioms TreeColors.Signals.lower
#print axioms TreeColors.PlotScale.sixtyFifthJump
#print axioms TreeColors.sixtySixthEntry
#print axioms TreeColors.sixtySixthWins
#print axioms TreeColors.Pairs.Link.inject
#print axioms TreeColors.Pairs.Link.onto
#print axioms TreeColors.Pairs.Link.fixed
#print axioms TreeColors.Pairs.remaining
#print axioms TreeColors.Pairs.complete
#print axioms TreeColors.Pairs.factor
#print axioms TreeColors.Pairs.forced
#print axioms TreeColors.Pairs.grow
#print axioms TreeColors.Pairs.construct
#print axioms TreeColors.Pairs.sharp
#print axioms TreeColors.Pairs.far
#print axioms TreeColors.PlotScale.sixtySixthJump
#print axioms TreeColors.sixtySeventhEntry
#print axioms TreeColors.sixtySeventhWins
#print axioms TreeColors.Positions.signature
#print axioms TreeColors.Positions.often
#print axioms TreeColors.Positions.compare
#print axioms TreeColors.Positions.append
#print axioms TreeColors.Positions.erdosRado
#print axioms TreeColors.Positions.longEnough
#print axioms TreeColors.Positions.transfer
#print axioms TreeColors.Positions.exactRun
#print axioms TreeColors.Positions.atPos
#print axioms TreeColors.Positions.plain
#print axioms TreeColors.Positions.hard
#print axioms TreeColors.Positions.lower
#print axioms TreeColors.PlotScale.sixtySeventhJump
#print axioms TreeColors.sixtyEighthEntry
#print axioms TreeColors.sixtyEighthWins
#print axioms TreeColors.Reciprocals.average
#print axioms TreeColors.Reciprocals.weighted
#print axioms TreeColors.Reciprocals.exchange
#print axioms TreeColors.Reciprocals.divides
#print axioms TreeColors.Reciprocals.gap
#print axioms TreeColors.Reciprocals.account
#print axioms TreeColors.Reciprocals.legal
#print axioms TreeColors.Reciprocals.attained
#print axioms TreeColors.Reciprocals.curtiss
#print axioms TreeColors.Reciprocals.sharp
#print axioms TreeColors.PlotScale.sixtyEighthJump
#print axioms TreeColors.sixtyNinthEntry
#print axioms TreeColors.sixtyNinthWins
#print axioms TreeColors.Wave.upper
#print axioms TreeColors.Wave.decreases
#print axioms TreeColors.Wave.half
#print axioms TreeColors.Wave.spectrum
#print axioms TreeColors.Wave.squareOff
#print axioms TreeColors.Wave.freq
#print axioms TreeColors.Wave.last
#print axioms TreeColors.Wave.dbl
#print axioms TreeColors.Wave.rising
#print axioms TreeColors.Wave.positive
#print axioms TreeColors.Wave.flatten
#print axioms TreeColors.Wave.uniform
#print axioms TreeColors.Wave.neverRise
#print axioms TreeColors.Wave.exactDrop
#print axioms TreeColors.Wave.necessary
#print axioms TreeColors.Wave.sharp
#print axioms TreeColors.PlotScale.sixtyNinthJump
#print axioms TreeColors.seventiethEntry
#print axioms TreeColors.seventiethWins
#print axioms TreeColors.Quotes.gain
#print axioms TreeColors.Quotes.charge
#print axioms TreeColors.Quotes.wait
#print axioms TreeColors.Quotes.up
#print axioms TreeColors.Quotes.count
#print axioms TreeColors.Quotes.second
#print axioms TreeColors.Quotes.liftLevel
#print axioms TreeColors.Quotes.large
#print axioms TreeColors.Quotes.order
#print axioms TreeColors.Quotes.double
#print axioms TreeColors.Quotes.lower
#print axioms TreeColors.PlotScale.seventiethJump
#print axioms TreeColors.seventyFirstEntry
#print axioms TreeColors.seventyFirstWins
#print axioms TreeColors.Loops.take
#print axioms TreeColors.Loops.size
#print axioms TreeColors.Loops.finish
#print axioms TreeColors.Loops.full
#print axioms TreeColors.Loops.sharp
#print axioms TreeColors.Loops.lower
#print axioms TreeColors.PlotScale.seventyFirstJump
#print axioms TreeColors.seventySecondEntry
#print axioms TreeColors.seventySecondWins
#print axioms TreeColors.Queue.restrictions
#print axioms TreeColors.Queue.stable
#print axioms TreeColors.Queue.optimum
#print axioms TreeColors.Queue.fake
#print axioms TreeColors.Queue.rigid
#print axioms TreeColors.Queue.cutoff
#print axioms TreeColors.Queue.cascade
#print axioms TreeColors.Queue.high
#print axioms TreeColors.Queue.lower
#print axioms TreeColors.PlotScale.seventySecondJump
#print axioms TreeColors.Certificate.chain072
