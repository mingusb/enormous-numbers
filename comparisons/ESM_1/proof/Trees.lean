import Graphs


/- CanopyWalk -/
namespace Canopy
noncomputable section

inductive Tree where
  | tip
  | fork (branch : Nat → Tree)

abbrev Scale := Nat → Nat

def batch (g : Nat → Scale) (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => g k (batch g n k)

def visit (g : Nat → Scale) (n : Nat) :=
  2 ^ (batch g n (g 0 n) + 1)

def run (b : Scale) : Tree → Scale :=
  Tree.rec (motive := fun _ => Scale) b (fun _ r => visit r)
end
end Canopy

/- CanopyPay -/
namespace Canopy
noncomputable section

structure Growing (f : Scale) : Prop where
  tall : ∀ n, n < f n
  order : ∀ {i j}, i ≤ j → f i ≤ f j
variable {g : Nat → Scale} {a b i j m n : Nat}

theorem first (u : ∀ i, Growing (g i)) (n i) :
    batch g n i < batch g n (i+1) :=
  (u i).tall _

theorem more (u : ∀ i, Growing (g i)) (n) (h : i ≤ j) :
    batch g n i ≤ batch g n j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ step => exact Nat.le_trans step (Nat.le_of_lt (first u _ _))

theorem starts (u : ∀ i, Growing (g i)) (n i) : n ≤ batch g n i :=
  more u n (Nat.zero_le _)

theorem follows (u : ∀ i, Growing (g i)) (h : m ≤ n) (i) :
    batch g m i ≤ batch g n i := by
  induction i with
  | zero => exact h
  | succ i ih => exact (u i).order ih

theorem earns (u : ∀ i, Growing (g i)) (h : i < g 0 n) :
    2 ^ (g i n) < visit g n := by
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  apply Nat.lt_succ_of_le
  exact Nat.le_trans ((u i).order (starts u n i)) (more u n (i:=i+1) h)

theorem visits (u : ∀ i, Growing (g i)) : Growing (visit g) where
  tall n := Nat.lt_trans ((u 0).tall n) (Nat.lt_trans Nat.lt_two_pow_self
    (earns u (Nat.lt_of_le_of_lt (Nat.zero_le n) ((u 0).tall n))))
  order h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ
    (Nat.le_trans (follows u h _) (more u _ ((u 0).order h))))
variable {b₀ : Scale}

theorem runs (b : Growing b₀) (t) : Growing (run b₀ t) := by
  induction t with
  | tip => exact b
  | fork _ ih => exact visits ih

theorem funded (b : Growing b₀) (t : Nat → Tree) (h : i < run b₀ (t 0) n) :
    2 ^ run b₀ (t i) n < run b₀ (.fork t) n :=
  earns (g:=fun j => run b₀ (t j)) (fun j => runs b (t j)) h

theorem across (b : Growing b₀) (t : Nat → Tree) (h : i ≤ n) :
    2 ^ run b₀ (t i) n < run b₀ (.fork t) n :=
  funded b t (Nat.lt_of_le_of_lt h ((runs b _).tall _))

theorem inside (b : Growing b₀) (t : Nat → Tree) (h : i ≤ n) :
    run b₀ (t i) n < run b₀ (.fork t) n :=
  Nat.lt_trans Nat.lt_two_pow_self (across b t h)
end
end Canopy

/- CanopyNetwork -/
namespace Canopy
open Classical
noncomputable section

def Lane : Nat → Type
  | 0 => Nat
  | n+1 => Lane n → Lane n

abbrev Frame := (d : Nat) → Nat → Lane d

def blank : (d : Nat) → Lane d
  | 0 => (0 : Nat)
  | d+1 => fun _ => blank d

def initial (p x y : Nat) : Frame
  | 0 => fun | 0 => p | 1 => x | 2 => y | _ => (0 : Nat)
  | d+1 => fun _ => blank (d+1)

def setPort (s : Frame) (d i : Nat) (v : Lane d) : Frame :=
  fun k j => if h : d = k then if j = i then h ▸ v else s k j else s k j

abbrev natWire (s : Frame) (i : Nat) : Nat := s 0 i

inductive Net where
  | equal (d i j : Nat)
  | apply (d f i j : Nat)
  | after (i j : Nat)
  | sum (i j k : Nat)
  | product (i j k : Nat)
  | probe (i j : Nat)
  | deny (p q : Net)
  | hide (d i : Nat) (p : Net)
  | access (d i j k : Nat) (p : Net)

def signal (u : Scale) : Net → Frame → Prop
  | .equal d i j, s => s d i = s d j
  | .apply d f i j, s => s (d+1) f (s d i) = s d j
  | .after i j, s => natWire s i + 1 = natWire s j
  | .sum i j k, s => natWire s i + natWire s j = natWire s k
  | .product i j k, s => natWire s i * natWire s j = natWire s k
  | .probe i j, s => u (natWire s i) = natWire s j
  | .deny p q, s => ¬ (signal u p s ∧ signal u q s)
  | .hide d i p, s => ∃ v, signal u p (setPort s d i v)
  | .access d i j k p, s =>
      Acc (fun y x => signal u p (setPort (setPort s d i x) d j y)) (s d k)

abbrev Edge := Nat → Nat → Prop

def edges (u : Scale) (q : Net) (p : Nat) : Edge :=
  fun y x => signal u q (initial p x y)
end
end Canopy

/- CanopyPorts -/
namespace Canopy
open Classical
noncomputable section

def pack (i j : Nat) := (i+j)*(i+j)+i

def port : Net → Nat
  | .equal d i j => pack 0 (pack d (pack i j))
  | .apply d f i j => pack 1 (pack d (pack f (pack i j)))
  | .after i j => pack 2 (pack i j)
  | .sum i j k => pack 3 (pack i (pack j k))
  | .product i j k => pack 4 (pack i (pack j k))
  | .probe i j => pack 5 (pack i j)
  | .deny p q => pack 6 (pack (port p) (port q))
  | .hide d i p => pack 7 (pack d (pack i (port p)))
  | .access d i j k p => pack 8 (pack d (pack i (pack j (pack k (port p)))))

def plug (e : Nat) : Net :=
  if h : ∃ q, port q = e then choose h else .after 1 2
end
end Canopy

/- CanopyAddress -/
namespace Canopy
open Classical
noncomputable section

theorem lowerSquare {i j k l} (a : i+j < k+l) : pack i j < pack k l := by
  have e := Nat.mul_le_mul a a
  have b : (i+j+1)*(i+j+1) ≤ (k+l)*(k+l) := e
  rw [Nat.mul_succ,Nat.succ_mul] at b
  unfold pack
  omega

theorem unpack {i j k l} : pack i j = pack k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have l₁ := Nat.le_of_not_gt (fun v => (Nat.ne_of_lt (lowerSquare v)) h)
    have l₂ := Nat.le_of_not_gt (fun v => (Nat.ne_of_lt (lowerSquare v)) h.symm)
    have g := Nat.le_antisymm l₂ l₁
    unfold pack at h
    rw [g] at h
    omega
  rintro ⟨rfl,rfl⟩
  rfl

theorem port_unique {p q : Net} (h : port p = port q) : p = q := by
  induction p generalizing q <;> cases q <;> simp [port,unpack] at h ⊢ <;> grind

theorem plugged (q : Net) : plug (port q) = q := by
  have e : ∃ r, port r = port q := ⟨q,rfl⟩
  unfold plug
  rw [dite_eq_left e]
  exact port_unique (choose_spec e)
end
end Canopy

/- CanopyDescent -/
namespace Canopy
open Classical
noncomputable section

def ahead {α : Type} (a : α) (s : Nat → α) : Nat → α
  | 0 => a
  | i+1 => s i

def chosen (x : Nat) := ahead (x+1) id

def unfoldAt {r : Edge} {x : Nat} (a : Acc r x) : Tree :=
  Acc.rec (motive := fun _ _ => Tree) (fun y _ f => .fork fun i =>
    if h : r (chosen y i) y then f (chosen y i) h else .tip) a

def descend (r : Edge) (x : Nat) : Tree :=
  if a : Acc r x then unfoldAt a else .tip

def forest (u : Scale) (e : Nat) : Tree :=
  .fork fun p => .fork (descend (edges u (plug e) p))

def reflect (b : Scale) (t : Tree) : Tree :=
  .fork (ahead t (forest (run b t)))
end
end Canopy

/- CanopyReach -/
namespace Canopy
open Classical
noncomputable section
variable {u b : Scale} {r : Edge} {p x y m n i : Nat}

theorem restored (a : Acc r x) : descend r x = .fork (fun j =>
    if r (chosen x j) x then descend r (chosen x j) else .tip) := by
  unfold descend
  rw [dite_eq_left a]
  cases a with
  | intro x h =>
    change Tree.fork (fun j => if e : r (chosen x j) x then
      unfoldAt (h (chosen x j) e) else .tip) = _
    congr 1
    funext j
    by_cases e : r (chosen x j) x
    · rw [dite_eq_left e,ite_eq_left e,dite_eq_left (h _ e)]
    rw [dite_eq_right e,ite_eq_right e]

theorem atLeast (w : Growing b) (t) (n) : b n ≤ run b t n := by
  induction t with
  | tip => exact Nat.le_refl _
  | fork g ih => exact Nat.le_trans (ih 0) (Nat.le_of_lt (inside w g (Nat.zero_le n)))

theorem followsEdge (w : Growing b) (a : Acc r x) (d : r (chosen x i) x) (l : i ≤ n) :
    2 ^ run b (descend r (chosen x i)) n < run b (descend r x) n := by
  have e := across w (fun j => if r (chosen x j) x then descend r (chosen x j) else .tip) l
  rw [ite_eq_left d] at e
  rw [restored a]
  exact e

def tower : Nat → Nat → Nat
  | 0, k => k
  | h+1, k => 2 ^ tower h k

theorem vertical (w : Growing b) (g : Nat → Tree) (h : i ≤ n)
    (a : m ≤ run b (g i) n) : 2 ^ m < run b (.fork g) n :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) a) (across w g h)

theorem reflected (w : Growing b) (t q) (h : port q+1 < run b t n)
    (l : p ≤ n) (d : x ≤ n) :
    tower 3 (run b (descend (edges (run b t) q p) x) n) < run b (reflect b t) n := by
  have c := across w (descend (edges (run b t) q p)) d
  have e := vertical w (fun j => Tree.fork (descend (edges (run b t) q j))) l (Nat.le_of_lt c)
  have a := funded w (ahead t (forest (run b t))) (i:=port q+1) h
  rw [ahead,forest,plugged] at a
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt e)) a

theorem mirror (w : Growing b) (t n) :
    2 ^ run b t n < run b (reflect b t) n :=
  across w (ahead t (forest (run b t))) (i:=0) (Nat.zero_le n)
end
end Canopy

/- CanopyRace -/
namespace Canopy
open Classical
noncomputable section

def accepts (u : Scale) (q : Net) (p x : Nat) :=
  signal u q (initial p x (x+1))

def firstHit (u : Scale) (q : Net) (p m : Nat) :=
  accepts u q p m ∧ ∀ i, i < m → ¬ accepts u q p i

def advance (q : Net) : Net :=
  let a := Net.after 1 2
  let c := Net.deny a (.deny q q)
  .deny c c
variable {b u : Scale} {p x y m n : Nat} {q : Net}

theorem circuit : edges u (advance q) p y x ↔ y = x+1 ∧ ¬ accepts u q p x := by
  change (¬ (¬ (x+1 = y ∧ ¬ (_ ∧ _)) ∧ ¬ (x+1 = y ∧ ¬ (_ ∧ _)))) ↔ _
  by_cases h : y = x+1
  · subst y
    simp only [accepts, true_and, and_self, not_not]
  simp [Ne.symm h,h]

theorem steps (w : Growing b) (a : firstHit u q p m) (k : Nat) (x : Nat) (h : x+k = m) (n) :
    Acc (edges u (advance q) p) x ∧
    tower k (b n) ≤ run b (descend (edges u (advance q) p) x) n := by
  induction k generalizing x with
  | zero =>
    refine ⟨Acc.intro x ?_,atLeast w _ _⟩
    intro y e
    exact False.elim ((circuit.mp e).2 (by rw [Nat.add_zero] at h; rw [h]; exact a.1))
  | succ k ih =>
    obtain ⟨d,t⟩ := ih (x+1) (by omega)
    have e : Acc (edges u (advance q) p) x := by
      refine Acc.intro x ?_
      intro y g
      rw [(circuit.mp g).1]
      exact d
    have c : edges u (advance q) p (chosen x 0) x :=
      circuit.mpr ⟨rfl,a.2 _ (by omega)⟩
    exact ⟨e,Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) t)
      (followsEdge w e c (Nat.zero_le n)))⟩

theorem tower_order (k) (h : x ≤ y) : tower k x ≤ tower k y := by
  induction k with
  | zero => exact h
  | succ _ ih => exact Nat.pow_le_pow_right (by decide) ih

theorem tower_plus (k j z) : tower (k+j) z = tower j (tower k z) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,tower,ih,tower]

theorem race (w : Growing b) (t : Tree)
    (a : firstHit (run b t) q p m) (d : port (advance q)+1 < run b t n) (l : p ≤ n) :
    tower (m+3) (b n) < run b (reflect b t) n := by
  rw [tower_plus]
  exact Nat.lt_of_le_of_lt (tower_order _ (steps w a m 0 (Nat.zero_add m) n).2)
    (reflected w t _ d l (Nat.zero_le _))
end
end Canopy

/- CanopyEscape -/
namespace Canopy
open Classical
noncomputable section

def computes (u : Scale) (q : Net) (v : Scale) :=
  ∀ n i, accepts u q n i ↔ i = v n
variable {b f : Scale} {n i j : Nat} {q : Net} {t : Tree}

theorem correct (h : computes (run b t) q f) (n) :
    firstHit (run b t) q n (f n) :=
  ⟨(h n _).mpr rfl,fun i u v => Nat.ne_of_lt u ((h n i).mp v)⟩

theorem uniformly (w : Growing b) (a : computes (run b t) q f)
    (h : port (advance q)+1 ≤ n) :
    tower (f n+3) (b n) < run b (reflect b t) n :=
  race w t (correct a _) (Nat.lt_of_le_of_lt h ((runs w t).tall n)) (Nat.le_refl _)

theorem tower_high (i j : Nat) : i ≤ tower i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i h => exact Nat.lt_of_le_of_lt h Nat.lt_two_pow_self
end
end Canopy

/- CanopyElevation -/
namespace Canopy
noncomputable section

def Tier : Nat → Type
  | 0 => Tree
  | n+1 => Tier n → Tier n

def fan : (d : Nat) → (Nat → Tier d) → Tier d
  | 0, s => Tree.fork s
  | d+1, s => fun x => fan d (fun i => s i x)

def idle : (d : Nat) → Tier d
  | 0 => Tree.tip
  | _+1 => id

def gauge : (d : Nat) → Tier d → Tree
  | 0, t => t
  | d+1, f => gauge d (f (idle d))

def march (d : Nat) (f : Tier (d+1)) (x : Tier d) (t : Tree) : Tier d :=
  Tree.rec (motive := fun _ => Tier d)
    (f x) (fun _ r => f (fan d (ahead x r))) t

def orbit (d : Nat) (f : Tier (d+1)) (x : Tier d) : Nat → Tier d
  | 0 => f x
  | i+1 =>
    let y := orbit d f x i
    march d f y (gauge d y)

def raise (d : Nat) : Tier (d+2) :=
  fun f x => fan d (orbit d f x)

abbrev Jump := Tree → Tree

def start (u : Jump) : (d : Nat) → Tier (d+1)
  | 0 => u
  | d+1 => raise d

def useAt (u : Jump) (x : Tree) : (d : Nat) → Tier d → Tree
  | 0, t => t
  | 1, f => f x
  | d+2, f => useAt u x (d+1) (f (start u d))

def level (u : Jump) (x : Tree) (d : Nat) :=
  useAt u x (d+1) (start u d)

def crown (u : Jump) (x : Tree) := Tree.fork (level u x)
end
end Canopy

/- CanopyLevels -/
namespace Canopy
noncomputable section
variable {b : Scale} {u : Jump} {x : Tree} {d i n : Nat}

theorem crown_above (w : Growing b) (u x n) :
    2 ^ run b (u x) n < run b (crown u x) n :=
  across w (level u x) (Nat.zero_le n)
end
end Canopy

/- CanopyReturn -/
namespace Canopy
noncomputable section

def explore : Tree → Jump → Jump :=
  Tree.rec (motive := fun _ => Jump → Jump) crown
    (fun _ go u =>
      let v := crown u
      crown (fun x => .fork (ahead (v x) (fun i => go i v x))))

def excursion (b : Scale) (t : Tree) : Tree :=
  let guide := crown (reflect b) t
  explore guide (reflect b) guide

def stage (b : Scale) : Nat → Tree
  | 0 => .tip
  | n+1 => excursion b (stage b n)

def atlas (b : Scale) := Tree.fork (stage b)

def core (b : Scale) :=
  explore (atlas b) (excursion b) (atlas b)

def finish (b : Scale) := run b (reflect b (core b))
end
end Canopy

/- CanopyStages -/
namespace Canopy
noncomputable section
variable {b : Scale} {m n i k : Nat} {t : Tree}

theorem elevatedGuide (w : Growing b) (g u x n) :
    2 ^ run b (u x) n < run b (explore g u x) n := by
  cases g with
  | tip => exact crown_above w u x n
  | fork q =>
    let h : Jump := fun x => .fork (ahead (crown u x)
      (fun i => explore (q i) (crown u) x))
    have a : run b (crown u x) n < run b (h x) n :=
      inside w (ahead (crown u x) (fun i => explore (q i) (crown u) x)) (Nat.zero_le n)
    exact Nat.lt_trans (crown_above w u x n)
      (Nat.lt_trans a (Nat.lt_trans Nat.lt_two_pow_self (crown_above w h x n)))

theorem boundary (w : Growing b) (t n) :
    run b (crown (reflect b) t) n < run b (excursion b t) n := by
  let g := crown (reflect b) t
  exact Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans (mirror w g n)
    (Nat.lt_trans Nat.lt_two_pow_self (elevatedGuide w g (reflect b) g n)))

theorem through (w : Growing b) (t n) :
    run b (reflect b t) n < run b (excursion b t) n :=
  Nat.lt_trans Nat.lt_two_pow_self
    (Nat.lt_trans (crown_above w (reflect b) t n) (boundary w t n))

theorem pass (w : Growing b) (t n) :
    run b t n < run b (excursion b t) n :=
  Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans (mirror w t n) (through w t n))

theorem visited (w : Growing b) (h : i < b n) :
    2 ^ run b (stage b i) n < run b (atlas b) n :=
  funded w (stage b) h

theorem centre (w : Growing b) (n) :
    run b (atlas b) n < run b (core b) n :=
  Nat.lt_trans (pass w (atlas b) n)
    (Nat.lt_trans Nat.lt_two_pow_self (elevatedGuide w (atlas b) (excursion b) (atlas b) n))

theorem complete (w : Growing b) (h : i < b n) :
    2 ^ run b (stage b i) n < finish b n :=
  Nat.lt_trans (visited w h) (Nat.lt_trans (centre w n)
    (Nat.lt_trans Nat.lt_two_pow_self (mirror w (core b) n)))

theorem more_height (h : i ≤ k) (x) : tower i x ≤ tower k x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)
end
end Canopy

/- CanopySoundings -/
namespace Canopy
open Classical
noncomputable section
universe u v
variable {X : Type u} {Y : Type v}

def selections : List X → List (List X)
  | [] => [[]]
  | a::s =>
    let tails := selections s
    tails ++ tails.map (a :: ·)

def cross (a : List X) (b : List Y) := a.flatMap fun i => b.map (i,·)

abbrev Gauge (X : Type u) := X → X → Prop

abbrev Panel (X : Type u) := List (Gauge X)

abbrev Reading (X : Type u) := Panel X × Panel X

abbrev Wiring (X : Type u) := List (Reading X × Reading X × Reading X)

def readout (l : Panel X) (x y : X) : Reading X :=
  (l.filter (fun r => decide (r x y)), l.filter (fun r => decide (r y x)))

def cards (l : Panel X) := cross (selections l) (selections l)

def plugs (l : Panel X) :=
  let a := cards l
  cross a (cross a a)

def path (l : Panel X) (c : Wiring X) (x y a b : X) :=
  (readout l x a,readout l a y,readout l a b) ∈ c

def sound (l : Panel X) (c : Wiring X) : Gauge X :=
  fun x y => Acc (path l c x y) x

def survey (l : Panel X) : Nat → Panel X
  | 0 => l
  | k+1 =>
    let r := survey l k
    r ++ (selections (plugs r)).map (sound r)

def tapes (l : Panel X) (s : Nat → X) : List (Nat → Prop) :=
  (selections (cards l)).map fun c i => readout l (s i) (s i) ∈ c

def track (a : Nat → Prop) : Edge := fun y x => y = x+1 ∧ a x

def ignition (s : List (Nat → Prop)) :=
  Tree.fork fun i => descend (track (s[i]?.getD (fun _ => False))) 0

def spark (n : Nat) := 2^(n+1)

def prime (s : List (Nat → Prop)) (n : Nat) :=
  run spark (ignition s) (s.length+n)
end
end Canopy

/- CanopyPanels -/
namespace Canopy
open Classical
noncomputable section
universe u v
variable {X : Type u} {Y : Type v}
variable {p : Gauge X} {l : Panel X} {x y x' y' : X}

theorem kept (l : List X) (b : X → Bool) : l.filter b ∈ selections l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons a s ih =>
    rw [selections,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    exact List.mem_append_left _ ih

theorem pairing {x : X} {y : Y} {a b} (s : x ∈ a) (t : y ∈ b) : (x,y) ∈ cross a b :=
  List.mem_flatMap.mpr ⟨x,s,List.mem_map.mpr ⟨y,t,rfl⟩⟩

theorem covered (l : Panel X) (x y) : readout l x y ∈ cards l :=
  pairing (kept _ _) (kept _ _)

theorem swapped (h : readout l x y = readout l x' y') :
    readout l y x = readout l y' x' := congrArg Prod.swap h

theorem detects (h : readout l x y = readout l x' y') (b : p ∈ l) :
    p x y ↔ p x' y' := by
  have t := congrArg (fun f => p ∈ f.1) h
  simpa only [readout,List.mem_filter,b,true_and,decide_eq_true_eq,eq_iff_iff] using t

theorem preserve {l' : Panel X} (h : readout (l++l') x y = readout (l++l') x' y') :
    readout l x y = readout l x' y' := by
  refine Prod.ext ?_ ?_
  · exact List.filter_congr fun q e => by
      exact decide_eq_decide.mpr (detects h (List.mem_append_left _ e))
  · exact List.filter_congr fun q e => by
      exact decide_eq_decide.mpr (detects (swapped h) (List.mem_append_left _ e))

theorem noCycle {r : X → X → Prop} (h : Acc r x) : ¬r x x := by
  induction h with
  | intro a _ ih => exact fun p => ih a p p

def testPair (l : Panel X) (a b : Reading X) :=
  (plugs l).filter fun s => decide (s.1 = a ∧ s.2.1 = b)

theorem probePath (l : Panel X) (a b) (x y z t) :
    path l (testPair l a b) x y z t ↔ readout l x z = a ∧ readout l z y = b := by
  have k : (readout l x z,readout l z y,readout l z t) ∈ plugs l :=
    pairing (covered _ _ _) (pairing (covered _ _ _) (covered _ _ _))
  simp only [path,testPair,List.mem_filter,k,true_and,decide_eq_true_eq]

theorem pairWorks (l : Panel X) (a b) (x y) :
    sound l (testPair l a b) x y ↔ ¬∃ z, readout l x z = a ∧ readout l z y = b := by
  constructor
  · rintro h ⟨z,t⟩
    exact noCycle (Acc.inv h ((probePath _ _ _ _ _ _ _).mpr t))
      ((probePath _ _ _ _ _ _ _).mpr t)
  intro h
  exact Acc.intro x fun z e => False.elim (h ⟨z,(probePath _ _ _ _ _ _ _).mp e⟩)

theorem betweenSites {n} (h : readout (survey l (n+1)) x y = readout (survey l (n+1)) x' y')
    (z : X) : ∃ z', readout (survey l n) x z = readout (survey l n) x' z' ∧
                    readout (survey l n) z y = readout (survey l n) z' y' := by
  let s := survey l n
  have e : sound s (testPair s (readout s x z) (readout s z y)) ∈ survey l (n+1) := by
    rw [survey]
    exact List.mem_append_right _ (List.mem_map_of_mem (kept _ _))
  have t := detects h e
  rw [pairWorks,pairWorks] at t
  apply Classical.byContradiction
  intro d
  exact t.mpr (fun ⟨v,a,b⟩ => d ⟨v,a.symm,b.symm⟩) ⟨z,rfl,rfl⟩
end
end Canopy

/- CanopyStarter -/
namespace Canopy
open Classical
noncomputable section
universe u
variable {X : Type u} {l : Panel X} {s : Nat → X} {r : Nat → Prop}
  {i j n m : Nat} {w : List (Nat → Prop)}

theorem tape (h : ∀ i j, readout l (s i) (s i) = readout l (s j) (s j) → (r i ↔ r j)) :
    r ∈ tapes l s := by
  let yes := fun a => decide (∃ i, readout l (s i) (s i) = a ∧ r i)
  refine List.mem_map.mpr ⟨(cards l).filter yes,kept _ _,?_⟩
  funext i
  apply propext
  simp only [List.mem_filter,covered,true_and,yes,decide_eq_true_eq]
  exact ⟨fun ⟨j,e,p⟩ => (h j i e).mp p,fun p => ⟨i,rfl,p⟩⟩

theorem lit : Growing spark where
  tall n := Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  order h := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)

theorem safe (h : ¬ r m) (e : i+n = m) : Acc (track r) i := by
  induction n generalizing i with
  | zero =>
    have : i = m := e
    subst i
    exact Acc.intro m fun _ a => False.elim (h a.2)
  | succ n ih =>
    refine Acc.intro i ?_
    intro j a
    rw [a.1]
    exact ih (by omega)

theorem fires (a : Acc (track r) i) (p : ∀ j, i ≤ j → j < i+m → r j) (n) :
    tower m (spark n) ≤ run spark (descend (track r) i) n := by
  induction m generalizing i with
  | zero => exact atLeast lit _ _
  | succ m ih =>
    have e : track r (chosen i 0) i := ⟨rfl,p i (Nat.le_refl _) (by omega)⟩
    have u := ih (i:=i+1) (a.inv e) (fun j x y => p j (by omega) (by omega))
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) u)
      (followsEdge lit a e (Nat.zero_le n)))

theorem charge (v : r ∈ w) (h : ∃ i, ¬ r i) (p : ∀ i, i < m → r i) (n) :
    tower (m+1) (spark (w.length+n)) < prime w n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp v
  obtain ⟨j,u⟩ := h
  have a := safe u (Nat.zero_add _)
  have t := fires (m:=m) a (fun i _ r => p i (by omega)) (w.length+n)
  have l : i ≤ w.length+n := by omega
  have b := across lit (fun k => descend (track (w[k]?.getD (fun _ => False))) 0) l
  rw [List.getElem?_eq_getElem hi] at b
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) t) b
end
end Canopy

/- CanopySites -/
namespace Canopy
noncomputable section

abbrev Datum.{u} := (A : Type u) × A

def box.{u} {A : Type u} (x : A) : Datum.{u} := ⟨A,x⟩

abbrev Mark := Nat × Datum.{4}

structure Algebra where
  space : Type 5
  input : Mark → space
  mix : space → space → space

def respects (f : (a : Algebra) → a.space) :=
  ∀ (a b : Algebra) (h : a.space → b.space),
    (∀ m, h (a.input m) = b.input m) →
    (∀ x y, h (a.mix x y) = b.mix (h x) (h y)) → h (f a) = f b

abbrev Message := { f : (a : Algebra) → a.space // respects f }

def send (m : Mark) : Message :=
  ⟨fun a => a.input m, fun _ _ _ e _ => e m⟩

def tie (u v : Message) : Message :=
  ⟨fun a => a.mix (u.val a) (v.val a), fun a b h e p => by
    rw [p,u.property a b h e p,v.property a b h e p]⟩

def bin.{u} (tag : Nat) (d : Datum.{u}) : Nat × Datum.{max (u+1) 4} :=
  (tag,box (ULift.up.{4} d))

def number (n : Nat) := send (bin 0 (box n))

structure Socket.{u} where
  current : Datum.{u}
  link : (B : Type u) × (current.1 → B)
  memory : List current.1
  free : Type u

def vacant.{u} : Socket.{u} :=
  ⟨box (ULift.up.{u} 0),⟨ULift.{u} Nat,id⟩,[],ULift.{u} Nat⟩

structure UnitPort where
  message : Message
  counter : Nat
  low : Socket.{0}
  middle : Socket.{1}
  high : Socket.{2}
  top : Socket.{3}

def rest : UnitPort := ⟨number 0,0,vacant,vacant,vacant,vacant⟩

structure Site where
  channel : Nat → Message
  circuit : Nat → UnitPort

def station (n : Nat) : Site := ⟨fun _ => number n,fun _ => rest⟩
end
end Canopy

/- CanopySignals -/
namespace Canopy
noncomputable section

abbrev Sensor.{u,v} (A : Type u) (B : Type v) := A → A → B

def combinations.{u,v} {A : Type u} {B : Type v}
    (s : List (Sensor A B)) (op : B → B → B) : List (Sensor A B) :=
  let pairs := cross s s
  (pairs.map fun (f,g) x y => op (f x y) (g x y)) ++
  (pairs.map fun (f,g) x y => op (f x y) (g y x))

def singles.{u} : List (Sensor Socket.{u} Datum.{u}) :=
  [fun x _ => x.current,
   fun x _ => box (x.link.2 x.current.2),
   fun x _ => box x.link.2,
   fun x _ => box x.memory,
   fun x _ => box (x.current.2 :: x.memory),
   fun x _ => box ([] : List x.free),
   fun x _ => box (fun _ : x.current.1 => x.current.2)]

def readings.{u} : List (Sensor Socket.{u} Datum.{u}) :=
  singles ++ combinations singles.{u} (fun (x y : Datum.{u}) => box.{u} (x.2,y.2))

def channels.{u} : List (Sensor Socket.{u} (Type u)) :=
  [fun x _ => x.current.1, fun x _ => x.link.1, fun x _ => x.free]

def spaces.{u} : List (Sensor Socket.{u} (Type u)) :=
  channels ++ (channels.map fun f x y => List (f x y)) ++
  combinations channels Prod ++ combinations channels (fun a b => a → b)

def direct.{u} (a : Datum.{u} → Message) (b : Datum.{u+1} → Message) :
    List (Sensor Socket.{u} Message) :=
  (readings.map fun f x y => a (f x y)) ++
  (spaces.map fun f x y => b (box (f x y))) ++
  (readings.map fun f x y => b (box (f x y)))

def lifted.{u,v} (a : Datum.{max u v} → Message) (b : Datum.{max u v+1} → Message) :
    List (Sensor Socket.{u} Message) :=
  (spaces.map fun f x y => b (box (ULift.{v} (f x y)))) ++
  (readings.map fun f x y => a (box (ULift.up.{v} (f x y).2)))

def fromSocket.{u} (f : UnitPort → Socket.{u}) (s : List (Sensor Socket.{u} Message)) :
    List (Sensor UnitPort Message) := s.map fun g x y => g (f x) (f y)

def wire₀ (x : Datum.{0}) := send (bin 0 x)

def wire₁ (x : Datum.{1}) := send (bin 1 x)

def wire₂ (x : Datum.{2}) := send (bin 2 x)

def wire₃ (x : Datum.{3}) := send (bin 3 x)

def wire₄ (x : Datum.{4}) := send (4,x)

def fixtures :=
  [wire₀ (box ()), wire₀ (box false), wire₀ (box true),
   wire₀ (box True), wire₀ (box False),wire₁ (box Prop),
   wire₁ (box Unit),wire₁ (box Bool),wire₁ (box Nat),wire₁ (box Int),
   wire₂ (box Datum.{0}), wire₂ (box Type), wire₃ (box Datum.{1}),
   wire₃ (box (Type 1)), wire₄ (box Datum.{2}), wire₄ (box (Type 2))]

def arithmetic : List (Sensor Nat Nat) :=
  [fun i _ => i, fun _ j => j, fun _ _ => 0,
   Nat.add,Nat.sub,Nat.mul,Nat.div,Nat.mod,Nat.pow,min,max]

def numeric : List (Sensor UnitPort Message) :=
  (arithmetic ++ arithmetic.map (fun (f : Sensor Nat Nat) i j => f i j + 1) : List (Sensor Nat Nat)).map
    fun (f : Sensor Nat Nat) x y => number (f x.counter y.counter)

def localSensors : List (Sensor UnitPort Message) :=
  [fun x _ => x.message, fun x y => tie x.message y.message] ++
  numeric ++ fixtures.map (fun m _ _ => m)
open UnitPort

def panelSensors : List (List (Sensor UnitPort Message)) :=
  [localSensors,
   fromSocket low (direct wire₀ wire₁),
   fromSocket low (lifted.{0,0} wire₀ wire₁),
   fromSocket low (lifted.{0,1} wire₁ wire₂),
   fromSocket low (lifted.{0,2} wire₂ wire₃),
   fromSocket low (lifted.{0,3} wire₃ wire₄),
   fromSocket middle (direct wire₁ wire₂),
   fromSocket middle (lifted.{1,1} wire₁ wire₂),
   fromSocket middle (lifted.{1,2} wire₂ wire₃),
   fromSocket middle (lifted.{1,3} wire₃ wire₄),
   fromSocket high (direct wire₂ wire₃),
   fromSocket high (lifted.{2,2} wire₂ wire₃),
   fromSocket high (lifted.{2,3} wire₃ wire₄),
   fromSocket top (direct wire₃ wire₄),
   fromSocket top (lifted.{3,3} wire₃ wire₄)]
end
end Canopy

/- CanopyThreshold -/
namespace Canopy
noncomputable section

def window (w : Nat) := List.range w

def duration (w : Nat) := 2 ^ (2 ^ w)

abbrev Tap := Sensor UnitPort Message

def test (i j k : Nat) (f : Tap) : Gauge Site :=
  fun x y => x.channel i = f (y.circuit j) (y.circuit k)

def inputs (w i j : Nat) : Panel Site :=
  [fun x y => x.channel i = y.channel j,
   fun x y => x.circuit i = y.circuit j,
   fun x _ => x.circuit i = rest] ++
  (window w).flatMap fun k =>
    (fun x y => x.channel i = tie (y.channel j) (y.channel k)) ::
      panelSensors.flatten.map (test i j k)

def instruments (w : Nat) : Panel Site :=
  (window w).flatMap fun i => (window w).flatMap (inputs w i)

def spectrum (w : Nat) := tapes (survey (instruments w) (duration w)) station

def fuel : Scale
  | 0 => 1
  | k+1 =>
    let w := fuel k
    prime (spectrum w) w
end
end Canopy

/- CanopyInvestment -/
namespace Canopy
noncomputable section

def invest (b : Scale) : Tree → Scale :=
  Tree.rec (motive := fun _ => Scale) b
    (fun _ f => visit (fun i => finish (f i)))

def reserve := invest fuel (core fuel)

def value := finish reserve (reserve 0)
end
end Canopy

/- ColorCanopy -/
namespace TreeColors

noncomputable def hundredFourthEntry := Canopy.value
end TreeColors

/- CanopyBudget -/
namespace Canopy
noncomputable section

theorem fuel_step (k) : spark (fuel k) ≤ fuel (k+1) := by
  rw [fuel]
  exact Nat.le_trans (lit.order (Nat.le_add_left _ _)) (atLeast lit _ _)

theorem running : Growing fuel := by
  have a (k) := Nat.lt_of_lt_of_le (lit.tall (fuel k)) (fuel_step k)
  constructor
  · intro i
    induction i with
    | zero => exact Nat.zero_lt_succ _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (a i)
  intro i j h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (a _))

theorem awake : 32 ≤ fuel 2 :=
  Nat.le_trans (lit.order (fuel_step 0)) (fuel_step 1)
variable {b : Scale}

theorem raisedIncome (w : Growing b) : Growing (finish b) :=
  runs w _

theorem income (w : Growing b) (n) : 2 ^ b n < finish b n :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (atLeast w _ _))
    (mirror w (core b) n)

theorem firstIncome (w : Growing b) : 3 ≤ finish b 0 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ b 0 from w.tall 0)) (income w _)

theorem invest_grows (w : Growing b) (t) : Growing (invest b t) := by
  induction t with
  | tip => exact w
  | fork g ih => exact visits (g:=fun i => finish (invest b (g i))) fun i => raisedIncome (ih i)

theorem preserves (w : Growing b) (t) (n) : b n ≤ invest b t n := by
  induction t with
  | tip => exact Nat.le_refl _
  | fork f ih =>
    have e := earns (g:=fun i => finish (invest b (f i)))
      (fun i => raisedIncome (invest_grows w _)) (i:=0) (n:=n)
      (Nat.lt_of_le_of_lt (Nat.zero_le n) ((raisedIncome (invest_grows w _)).tall n))
    have h := Nat.lt_trans Nat.lt_two_pow_self (income (invest_grows w (f 0)) n)
    exact Nat.le_trans (ih 0) (Nat.le_of_lt
      (Nat.lt_trans h (Nat.lt_trans Nat.lt_two_pow_self e)))

theorem startup (w : Growing b) (t) : b 3 < invest b (.fork t) 0 := by
  let g := fun i => finish (invest b (t i))
  have a (i) : Growing (g i) := raisedIncome (invest_grows w _)
  have u : 3 ≤ g 0 0 := firstIncome (invest_grows w _)
  have h : b 3 < batch g 0 2 := by
    have l := Nat.lt_trans Nat.lt_two_pow_self (income (invest_grows w (t 1)) 3)
    exact Nat.lt_of_le_of_lt (preserves w _ _) (Nat.lt_of_lt_of_le l ((a 1).order u))
  have v := Nat.lt_of_lt_of_le h (more a 0 (show 2 ≤ g 0 0 by omega))
  exact Nat.lt_trans v (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)

theorem growing : Growing reserve := invest_grows running _

theorem funded_start : fuel 3 < reserve 0 := by
  unfold reserve
  have h := Nat.lt_of_le_of_lt (atLeast running _ _) (centre running 0)
  cases e : core fuel with
  | tip => rw [e] at h; exact False.elim (Nat.lt_irrefl _ h)
  | fork t => exact startup running t
end
end Canopy

/- NovaRule -/
namespace Nova
open Classical
noncomputable section

def variations : Nat → Zenith.Drive
  | 0 => Orbit.beyond
  | n+1 => Zenith.surge (variations n)

def part (n : Nat) := variations n Substitution.cross Strata.ring
  Spectrum.chorus (Spectrum.chorus Cadence.sweep) Cadence.flight

def tune (p : Nat → Nat) (x : Nat) := part (p x) p x

def height (p : Nat → Nat) (x : Nat) := p (tune (Zenith.height p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p ((j+1)*(j+1))

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ Galleries.cover limit i j := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩
end
end Nova

/- HarmonicsNova -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.nv_variations {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))))) e (fun _ _ => @Nova.variations) 2640 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h6 := h5.map h5
    let h8 := Form.num.map (h6.map h6)
    let h9 := e.with h8
    let h10 := h8.here e
    let h16 := h10.under Form.num
    let h17 := Form.num.here h9
    let h24 := Form.num.every ((h16.ap (h17.succ)).test ((Gate.zn_surge (h9.with Form.num)).ap (h16.ap h17)))
    refine h8.solve (((h10.ap (Gate.nat 0 h9)).test (Gate.or_beyond h9)).and h24) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [Nova.variations.eq_2,b,← h]
    rintro rfl
    exact ⟨Nova.variations.eq_1,Nova.variations.eq_2⟩
  decide

theorem Gate.nv_part {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Nova.part) 2750 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h9 := Gate.sp_chorus h1
    let h10 := ((((Gate.nv_variations h1).ap (Form.num.here e)).ap (Gate.su_cross h1)).ap (Gate.st_ring h1)).ap h9
    let h16 := Form.num.map Form.num
    exact (Form.num.abstract (h16.map h16) ((h10.ap (h9.ap (Gate.cad_sweep h1))).ap (Gate.cad_flight h1)))
  decide

theorem Gate.nv_tune {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Nova.tune) 2845 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h6 := (h1.here e).under Form.num
    let h7 := Form.num.here h2
    let h12 := Form.num.abstract Form.num ((((Gate.nv_part (h2.with Form.num)).ap (h6.ap h7)).ap h6).ap h7)
    exact (h1.abstract h1 h12)
  decide

theorem Gate.nv_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Nova.height) 2940 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h14 := Gate.nat 2 h3
    let h15 := ((Gate.l_add h3).ap (((Gate.nv_tune h3).ap ((Gate.zn_height h3).ap h5)).ap (Form.num.here h2))).ap h14
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap h15)))
  decide

theorem Gate.nv_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Nova.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h21 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h24 := ((Gate.nv_height h4).ap h6).ap (((Gate.l_mul h4).ap h21).ap h21)
    let h25 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h24
    let h29 := Form.num.map Form.truth
    exact (Form.num.abstract h29 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h25))))
  decide
end
end Harmonics

/- NovaGrowth -/
namespace Nova
open Classical
noncomputable section
open Strata Chime TreeColors Spectrum

theorem authorized : Spectrum.binary (Galleries.cover limit) :=
  fromBox condition (Harmonics.Gate.nv_condition Harmonics.desk Harmonics.Form.num) _ answers

theorem each (n : Nat) : Zenith.ascends (variations n) := by
  induction n with
  | zero => exact Zenith.root
  | succ _ g => exact g.next

theorem stage (n : Nat) : rising (part n) :=
  (((((each n).again Orbit.root).again Substitution.ground).again Strata.base).again diagonal.more).rise Cadence.takesOff

theorem transport (n : Nat) : lifts (part n) :=
  (((((each n).again Orbit.root).again Substitution.ground).again Strata.base).again diagonal.more).carry Cadence.takesOff Cadence.carries
variable {p : Rate} {x n m : Nat}

theorem leap (n) (t : fast p) (h : 256 ≤ x) : 2*part n p x < part (n+1) p x :=
  (each n).higher Orbit.root Substitution.ground Strata.base diagonal.more Cadence.takesOff t h (n:=1) (by have := t x h;omega)

theorem ordered (t : fast p) (h : 256 ≤ x) (a : n ≤ m) : part n p x ≤ part m p x := by
  induction a with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih <| Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_of_lt (leap k t h))

theorem ahead (t : fast p) (h : 256 ≤ x) (a : n < p x) : 2*part n p x < tune p x :=
  Nat.lt_of_lt_of_le (leap n t h) (ordered t h a)

theorem swift : rising tune := fun p t x h => stage (p x) p t x h

theorem lift : lifts tune := fun p q s t a x y h b =>
  Nat.le_trans (transport _ p q s t a x y h b) (ordered t (Nat.le_trans h b) (a x y h b))

theorem stronger (t : fast p) (h : 256 ≤ x) : 2*Zenith.flight p x < tune p x :=
  ahead t h (n:=2) (by have := t x h;omega)

theorem measure : Spectrum.pays (tune (ArrowRows.step (Summit.count Summit.rank103))) limit :=
  Zenith.measure.raise lift swift
end
end Nova

/- CanopyTile -/
namespace Canopy.Bridge
open Galleries
noncomputable section

def tiles : Algebra := ⟨Tile,fun m => .pixel m.2 m.1, Tile.lay⟩

def receive (u : Message) : Tile := u.val tiles

def transmit : Tile → Message
  | .pixel a n => send (n,a)
  | .lay x y => tie (transmit x) (transmit y)

theorem sent (t) : receive (transmit t) = t := by
  induction t with
  | pixel => rfl
  | lay x y a b =>
    change Tile.lay (receive (transmit x)) (receive (transmit y)) = _
    rw [a,b]

theorem returned (u) : transmit (receive u) = u := by
  apply Subtype.ext
  funext a
  exact u.property tiles a (fun t => (transmit t).val a) (fun _ => rfl) (fun _ _ => rfl)

theorem faithful {x y} : receive x = receive y ↔ x = y :=
  ⟨fun e => by rw [← returned x,← returned y,e],congrArg receive⟩

def filterOf.{u} (s : Socket.{u}) : Galleries.Filter.{u} :=
  ⟨s.current.1,s.link.1,s.free,s.link.2,s.current.2,s.memory⟩

def socketOf.{u} (s : Galleries.Filter.{u}) : Socket.{u} :=
  ⟨box s.tone,⟨s.target,s.apply⟩,s.trail,s.ground⟩

def pickPort (x : Site) (b : Bool) := x.circuit (b.toNat)

def palette (x : Site) : Palette :=
  ⟨fun b => receive (pickPort x b).message,fun b => (pickPort x b).counter,
   fun b => filterOf (pickPort x b).low,fun b => filterOf (pickPort x b).middle,
   fun b => filterOf (pickPort x b).high,fun b => filterOf (pickPort x b).top⟩

def unitOf (p : Palette) (b : Bool) : UnitPort :=
  ⟨transmit (p.images b),p.light b,
   socketOf (p.matte b),socketOf (p.silk b),socketOf (p.satin b),socketOf (p.gloss b)⟩

theorem paired (x b) : unitOf (palette x) b = pickPort x b := by
  simp only [unitOf,palette,returned]
  rfl

theorem palette_eq {x y} : palette x = palette y ↔ ∀ b, pickPort x b = pickPort y b := by
  constructor
  · intro e b
    rw [← paired x,← paired y,e]
  intro h
  unfold palette
  rw [show pickPort x = pickPort y from funext h]

def readSite (x : Site) : Image := (fun k => receive (x.channel k.val),palette x)

def writeSite (p : Image) : Site :=
  ⟨fun j => if h : j < 25 then transmit (p.1 ⟨j,h⟩) else number 0,
   fun n => unitOf p.2 (decide (n ≠ 0))⟩

theorem unplug (p b) : pickPort (writeSite p) b = unitOf p.2 b := by cases b <;> rfl

theorem onto (p) : readSite (writeSite p) = p := by
  apply Prod.ext
  · funext i
    simp only [readSite,writeSite,dite_eq_left i.isLt,sent]
  change palette (writeSite p) = _
  simp only [palette,unplug,unitOf,sent]
  rfl

theorem uniform (n) : readSite (station n) = solid n := rfl
end
end Canopy.Bridge

/- CanopyCorrespondence -/
namespace Canopy.Bridge
open Classical Galleries
noncomputable section

def echo (g : Tap) (i j : Bool) (x : Site) :=
  receive (g (pickPort x i) (pickPort x j))

def sampled (s : List Swatch) (l : List Tap) :=
  ∀ f ∈ s, ∃ g ∈ l, ∃ i j, (fun x => f (palette x)) = echo g i j

def atIndex (l : List Tap) (k : Nat) := l[k]?.getD (fun _ _ => number 0)

theorem atIndex_mem {l : List Tap} {k : Nat} (h : k < l.length) : atIndex l k ∈ l := by
  rw [atIndex,List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem includeOne {s l} (a : sampled s l) (b : l ∈ panelSensors) :
    sampled s panelSensors.flatten := by
  intro f e
  obtain ⟨g,w,h⟩ := a f e
  exact ⟨g,List.mem_flatten.mpr ⟨l,b,w⟩,h⟩

theorem add {s t l} (a : sampled s l) (b : sampled t l) : sampled (s++t) l := by
  intro f e
  exact (List.mem_append.mp e).elim (a _) (b _)
universe u
variable {A : Type u}

theorem listed {r : Palette → Duo A} {s : List (Tool A)} {l : List Tap}
    (ks : List Nat) (bounds : ∀ k ∈ ks, k < l.length)
    (reads : ∀ i j, s.map (fun g (x : Site) => g (r (palette x) i) (r (palette x) j)) =
      ks.map (fun k => echo (atIndex l k) i j)) :
    sampled (options r s) l := by
  intro f e
  obtain ⟨g,u,t⟩ := List.mem_flatMap.mp e
  obtain ⟨i,_,v⟩ := List.mem_flatMap.mp t
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp v
  have a := List.mem_map_of_mem
    (f:=fun z (x : Site) => z (r (palette x) i) (r (palette x) j)) u
  rw [reads] at a
  obtain ⟨k,m,h⟩ := List.mem_map.mp a
  exact ⟨_,atIndex_mem (bounds k m),i,j,h.symm⟩
end
end Canopy.Bridge

/- CanopyDictionary -/
namespace Canopy.Bridge
open Classical Galleries
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def pointIds : List Nat := [0,2,1,3,4,5,6,10,8,56,63,64]

def spaceIds : List Nat := [0,1,2,3,5,8,30,23,41,34]

def plainIds := pointIds ++ pointIds.map (147+·) ++ spaceIds.map (105+·)

def movedIds := pointIds.map (42+·) ++ spaceIds

theorem raw.{u} (r : Palette → Duo Galleries.Filter.{u}) (s : UnitPort → Socket.{u})
    (h : ∀ x i, r (palette x) i = filterOf (s (pickPort x i)))
    (a : Datum.{u} → Message) (b : Datum.{u+1} → Message) :
    sampled (options r (dyes (receive ∘ a) (receive ∘ b))) (fromSocket s (direct a b)) := by
  apply listed plainIds
  · change ∀ k ∈ plainIds, k < 252
    decide
  intro i j
  simp only [h]
  rfl

theorem via.{u,v} (r : Palette → Duo Galleries.Filter.{u}) (s : UnitPort → Socket.{u})
    (h : ∀ x i, r (palette x) i = filterOf (s (pickPort x i)))
    (a : Datum.{max u v} → Message) (b : Datum.{max u v+1} → Message) :
    sampled (options r (glazing.{u,v} (receive ∘ a) (receive ∘ b)))
      (fromSocket s (lifted.{u,v} a b)) := by
  apply listed movedIds
  · change ∀ k ∈ movedIds, k < 147
    decide
  intro i j
  simp only [h]
  rfl
end
end Canopy.Bridge

/- CanopyBasicTaps -/
namespace Canopy.Bridge
open Classical Galleries
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def staticIds : List Nat := [1,2,0,4,3,8,9,7,6,5,11,13,15,10,12,14].map (24+·)

def arithmeticIds : List Nat := [5,6,7,8,9,10,11,12,2,4,15,13,16,18]

theorem fixed : sampled (standards.map (fun a _ => a)) localSensors := by
  have e : standards.map (fun t (_ : Site) => t) =
      staticIds.map (fun k => echo (atIndex localSensors k) false false) := rfl
  intro f h
  obtain ⟨t,w,rfl⟩ := List.mem_map.mp h
  have b := List.mem_map_of_mem (f:=fun t (_ : Site) => t) w
  rw [e] at b
  obtain ⟨k,a,u⟩ := List.mem_map.mp b
  have l : ∀ j ∈ staticIds, j < 40 := by decide
  exact ⟨_,atIndex_mem (l k a),false,false,u.symm⟩

theorem firstSensors : sampled primary localSensors := by
  apply add
  · apply add fixed
    apply listed [0,1]
    · change ∀ k ∈ [0,1], k < 40
      decide
    intro i j
    rfl
  apply listed arithmeticIds
  · change ∀ k ∈ arithmeticIds, k < 40
    decide
  intro i j
  rfl
end
end Canopy.Bridge

/- CanopyChecks -/
namespace Canopy.Bridge
open Galleries UnitPort
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem installed {k} {s} (h : k < panelSensors.length)
    (e : sampled s panelSensors[k]) : sampled s panelSensors.flatten :=
  includeOne e (List.getElem_mem h)

theorem allSensors : sampled swatches panelSensors.flatten := by
  unfold swatches
  refine add (add (add (add (add (add (add (add (add (add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact installed (k:=0) (by decide) (firstSensors)
  · exact installed (k:=1) (by decide) (raw.{0} Palette.matte low (fun _ _ => rfl) wire₀ wire₁)
  · exact installed (k:=6) (by decide) (raw.{1} Palette.silk middle (fun _ _ => rfl) wire₁ wire₂)
  · exact installed (k:=10) (by decide) (raw.{2} Palette.satin high (fun _ _ => rfl) wire₂ wire₃)
  · exact installed (k:=13) (by decide) (raw.{3} Palette.gloss top (fun _ _ => rfl) wire₃ wire₄)
  · exact installed (k:=2) (by decide) (via.{0,0} Palette.matte low (fun _ _ => rfl) wire₀ wire₁)
  · exact installed (k:=3) (by decide) (via.{0,1} Palette.matte low (fun _ _ => rfl) wire₁ wire₂)
  · exact installed (k:=7) (by decide) (via.{1,1} Palette.silk middle (fun _ _ => rfl) wire₁ wire₂)
  · exact installed (k:=4) (by decide) (via.{0,2} Palette.matte low (fun _ _ => rfl) wire₂ wire₃)
  · exact installed (k:=8) (by decide) (via.{1,2} Palette.silk middle (fun _ _ => rfl) wire₂ wire₃)
  · exact installed (k:=11) (by decide) (via.{2,2} Palette.satin high (fun _ _ => rfl) wire₂ wire₃)
  · exact installed (k:=5) (by decide) (via.{0,3} Palette.matte low (fun _ _ => rfl) wire₃ wire₄)
  · exact installed (k:=9) (by decide) (via.{1,3} Palette.silk middle (fun _ _ => rfl) wire₃ wire₄)
  · exact installed (k:=12) (by decide) (via.{2,3} Palette.satin high (fun _ _ => rfl) wire₃ wire₄)
  · exact installed (k:=14) (by decide) (via.{3,3} Palette.gloss top (fun _ _ => rfl) wire₃ wire₄)
end
end Canopy.Bridge

/- CanopyInstruments -/
namespace Canopy.Bridge
open Galleries
noncomputable section
attribute [local irreducible] panelSensors backgrounds swatches depth
variable {w i j k : Nat} {x y x' y' : Site} {g : Gauge Site}

theorem inPanel (hi : i < w) (hj : j < w) (a : g ∈ inputs w i j) :
    g ∈ instruments w :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,a⟩⟩

theorem plain (hi : i < w) (hj : j < w) :
    (fun x y => x.channel i = y.channel j) ∈ instruments w :=
  inPanel hi hj (List.mem_append_left _ List.mem_cons_self)

theorem linked (hi : i < w) (hj : j < w) (hk : k < w) :
    (fun x y => x.channel i = tie (y.channel j) (y.channel k)) ∈ instruments w :=
  inPanel hi hj (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr hk,List.mem_cons_self⟩))

theorem pluggedIn (hi : i < w) (hj : j < w) :
    (fun x y => x.circuit i = y.circuit j) ∈ instruments w :=
  inPanel hi hj (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem resting (hi : i < w) :
    (fun x _ => x.circuit i = rest) ∈ instruments w :=
  inPanel hi hi (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem tapped {f : Tap} (hi : i < w) (hj : j < w) (hk : k < w)
    (a : f ∈ panelSensors.flatten) : test i j k f ∈ instruments w :=
  inPanel hi hj (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr hk,List.mem_cons_of_mem _ (List.mem_map_of_mem a)⟩))

theorem countTap : (fun x _ => number x.counter) ∈ panelSensors.flatten := by
  refine List.mem_flatten.mpr ⟨localSensors,?_,?_⟩
  · unfold panelSensors
    exact List.mem_cons_self
  exact List.getElem_mem (l:=localSensors) (n:=2) (by decide)

theorem fitsPin (a : 25 ≤ w) (i : Space) : i.val < w := Nat.lt_of_lt_of_le i.isLt a

theorem fitsBit (a : 25 ≤ w) (i : Bool) : i.toNat < w := by
  apply Nat.lt_of_lt_of_le _ a
  cases i <;> decide

theorem readings_match (a : 25 ≤ w)
    (h : readout (instruments w) x y = readout (instruments w) x' y') :
    palette x = palette y ↔ palette x' = palette y' := by
  rw [palette_eq,palette_eq]
  apply forall_congr'
  intro b
  have p := detects h (pluggedIn (fitsBit a b) (fitsBit a b))
  exact p

theorem detectsFixed {z : Site} {i : Nat} : readSite z = solid i ↔
    (∀ k : Space, z.channel k.val = number i) ∧ (∀ b, pickPort z b = rest) := by
  rw [← uniform]
  change (_,palette z) = (_,palette (station i)) ↔ _
  rw [Prod.mk.injEq,funext_iff,palette_eq]
  exact and_congr (forall_congr' fun _ => faithful) Iff.rfl

theorem calibrated (a : 25 ≤ w)
    (h : readout (instruments w) x y = readout (instruments w) x' y') :
    calibrate (readSite x) (readSite y) ↔ calibrate (readSite x') (readSite y') := by
  unfold calibrate
  rw [detectsFixed,detectsFixed]
  have p := fitsBit a false
  apply and_congr
  · apply forall_congr'
    intro i
    have e := detects (swapped h) (tapped (fitsPin a i) p p countTap)
    exact e
  apply forall_congr'
  intro b
  have e := detects (swapped h) (resting (fitsBit a b))
  exact e
end
end Canopy.Bridge

/- CanopyMasks -/
namespace Canopy.Bridge
open Galleries
noncomputable section
attribute [local irreducible] instruments panelSensors backgrounds swatches depth
variable {w : Nat} {x y x' y' : Site}

theorem matching (a : 25 ≤ w)
    (h : readout (instruments w) x y = readout (instruments w) x' y')
    (i : Space) {f} (p : f ∈ swatches) :
    matchAt i f (readSite x) (readSite y) ↔ matchAt i f (readSite x') (readSite y') := by
  obtain ⟨g,e,j,k,v⟩ := allSensors f p
  have z := detects h (tapped (fitsPin a i) (fitsBit a j) (fitsBit a k) e)
  change receive (x.channel _) = f (palette y) ↔ receive (x'.channel _) = f (palette y')
  rw [congrFun v y,congrFun v y',echo,echo,faithful,faithful]
  exact z

theorem basic (a : 25 ≤ w)
    (h : readout (instruments w) x y = readout (instruments w) x' y')
    {f} (p : f ∈ backgrounds) :
    f (readSite x) (readSite y) ↔ f (readSite x') (readSite y') := by
  unfold backgrounds at p
  rcases List.mem_cons.mp p with rfl|p
  · exact calibrated a h
  rcases List.mem_cons.mp p with rfl|p
  · exact readings_match a h
  obtain ⟨i,_,b⟩ := List.mem_flatMap.mp p
  rcases List.mem_append.mp b with t|u
  · rcases List.mem_append.mp t with r|s
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp r
      have z := detects h (plain (fitsPin a i) (fitsPin a j))
      exact faithful.trans (z.trans faithful.symm)
    obtain ⟨j,_,z⟩ := List.mem_flatMap.mp s
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp z
    have e := detects h (linked (fitsPin a i) (fitsPin a j) (fitsPin a k))
    exact faithful.trans (e.trans faithful.symm)
  obtain ⟨g,good,rfl⟩ := List.mem_map.mp u
  exact matching a h i good
end
end Canopy.Bridge

/- CanopyLayers -/
namespace Canopy.Bridge
open Galleries
noncomputable section
attribute [local irreducible] instruments panelSensors backgrounds swatches depth

def reads (l : Panel Site) (f : Plot Image) :=
  ∀ {x y x' y'}, readout l x y = readout l x' y' →
    (f (readSite x) (readSite y) ↔ f (readSite x') (readSite y'))
variable {l : Panel Site} {p q : Plot Image} {w d : Nat}

theorem closed {A : Art Image} (a : ∀ {f}, A f → reads l f)
    (e : mask A p) : reads l p := by
  induction e with
  | full => exact fun _ => Iff.rfl
  | base m => exact a m
  | flip _ h => exact fun s => h (swapped s)
  | stack _ _ h g => exact fun s => and_congr (h s) (g s)
  | invert _ h => exact fun s => not_congr (h s)

theorem factor (a : reads (survey l d) p) (b : reads (survey l d) q)
    {x y x' y'} (e : readout (survey l (d+1)) x y = readout (survey l (d+1)) x' y')
    (u : join p q (readSite x) (readSite y)) : join p q (readSite x') (readSite y') := by
  obtain ⟨z,r,s⟩ := u
  obtain ⟨t,c,g⟩ := betweenSites e (writeSite z)
  rw [← onto z] at r s
  exact ⟨_,(a c).mp r,(b g).mp s⟩

theorem layers_match (w₀ : 25 ≤ w) (t : printAt d p) :
    reads (survey (instruments w) d) p := by
  induction d generalizing p with
  | zero =>
    exact closed (fun e => fun h => basic w₀ h e) t
  | succ d ih =>
    refine closed ?_ t
    intro f e
    rcases e with v | ⟨r,s,x,y,rfl⟩
    · exact fun h => ih v (preserve h)
    exact fun h => ⟨factor (ih x) (ih y) h,factor (ih x) (ih y) h.symm⟩

theorem written (w₀ : 25 ≤ w) (t : printAt d p) (a : d ≤ duration w) :
    (fun i => p (solid i) (solid i)) ∈ spectrum w := by
  apply tape
  intro i j h
  exact layers_match w₀ (t.pad a) h
end
end Canopy.Bridge

/- CanopySeats -/
namespace Canopy.Bridge
open Galleries TreeColors
noncomputable section
attribute [local irreducible] depth backgrounds instruments duration hundredThirdEntry

theorem factorialEstimate {k n : Nat} (h : k ≤ n) : arrangements k ≤ n^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [arrangements,Nat.pow_succ]
    exact Nat.mul_le_mul (ih (Nat.le_of_succ_le h)) h

theorem polynomialEstimate (m w : Nat) (a : 25*m+2 ≤ 2^w) :
    (2^25)^m + 2 ≤ 2^(2^w) := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) a
  rw [Nat.pow_add,Nat.pow_mul] at b
  have v : 0 < (2^25)^m := Nat.pow_pos (by decide)
  omega

theorem allocation (m w : Nat) (d : m ≤ 2^25) (a : 25*m+2 ≤ 2^w) :
    arrangements m + 2 ≤ 2^(2^w) :=
  Nat.le_trans (Nat.add_le_add_right (factorialEstimate d) 2) (polynomialEstimate m w a)

theorem time {w} (h : 32 ≤ w) : depth + 2 ≤ duration w := by
  have a : 25*(2^25)+2 ≤ 2^w :=
    Nat.le_trans (by decide : 25*(2^25)+2 ≤ 2^32) (Nat.pow_le_pow_right (by decide) h)
  have d : arrangements (2^25) = depth := by delta depth; rfl
  have u : 2^(2^w) = duration w := by delta duration; rfl
  exact (congrArg (fun k => k+2 ≤ duration w) d).mp
    ((congrArg (fun m => arrangements (2^25)+2 ≤ m) u).mp
      (allocation (2^25) w (Nat.le_refl (2^25)) a))

def occurs (p : Plot Image) (k : Nat) := ∃ j, p (solid k) (solid j)

def available (p : Plot Image) := ∃ l, ∀ k, occurs p k → k < l

theorem fullRow :
    ∃ p k, printAt depth p ∧ available p ∧ occurs p k ∧
           hundredThirdEntry ≤ (k+1)*(k+1) := by
  obtain ⟨r,f,t,d,h⟩ := hundredThirdOptimum.1
  obtain ⟨s,u,e,g⟩ := seats h
  obtain ⟨m,b⟩ := d.2
  let mark := fun c : Cell => max c.1 c.2
  have a : s.map mark ≠ [] := by
    intro v
    have y := congrArg List.length v
    rw [List.length_map,g] at y
    have := hundredThirdLarge
    simp only [List.length_nil] at y
    omega
  obtain ⟨k,v,l⟩ := Exchanges.peak _ id a
  have q : hundredThirdEntry ≤ (k+1)*(k+1) := by
    rw [← g,← gridArea]
    refine u.length_le_of_subset ?_
    intro c w
    have j : max c.1 c.2 ≤ k := l _ (List.mem_map_of_mem w)
    exact inGrid.mpr ⟨Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) j),
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) j)⟩
  obtain ⟨⟨i,j⟩,r₀,rfl⟩ := List.mem_map.mp v
  have c : r (solid i) (solid j) := e _ r₀
  by_cases z : i ≤ j
  · have w : mark (i,j) = j := Nat.max_eq_right z
    refine ⟨turn r,_,t.reflect,⟨m,?_⟩,⟨i,by rw [w];exact c⟩,q⟩
    rintro a ⟨v,p⟩
    exact (b (v,a) p).2
  have w : mark (i,j) = i := Nat.max_eq_left (Nat.le_of_not_ge z)
  refine ⟨r,_,t,⟨m,?_⟩,⟨j,by rw [w];exact c⟩,q⟩
  rintro a ⟨v,p⟩
  exact (b (a,v) p).1
end
end Canopy.Bridge

/- CanopyProjection -/
namespace Canopy.Bridge
open Galleries
noncomputable section
attribute [local irreducible] depth Exchanges.rounds backgrounds instruments duration swatches spectrum Nova.limit

def band := face fun x => ∃ j, x = solid j

def row (p : Plot Image) := meet band (join p band)

def launch (p : Plot Image) := join (pair (cover Nova.limit)) (row p)
variable {d k i : Nat} {p : Plot Image}

theorem slack {m n : Nat} (a : m+2 ≤ n) : m+1 ≤ n+1 := by omega

theorem printedRow (a : printAt d p) (t : layers + 2 ≤ d) :
    printAt (d+2) (launch p) := by
  have h : 1 ≤ d := Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 2)
    (Nat.le_add_left _ _)) t
  have m := stripTest.pad h
  have v := (stripTest.pad (Nat.le_succ_of_le h)).take (a.via m)
  have e : layers+1 ≤ d+1 := slack t
  exact ((printed Nova.authorized).pad e).via v

theorem projected (i) : launch p (solid i) (solid i) ↔
    ∃ k, occurs p k ∧ i ≤ Nova.limit ((k+1)*(k+1)) := by
  constructor
  · rintro ⟨_,v,⟨k,rfl⟩,_,t,j,rfl⟩
    exact ⟨k,⟨j,t⟩,(answer (g:=cover Nova.limit) i k).mp v⟩
  rintro ⟨k,⟨j,b⟩,e⟩
  exact ⟨_,(answer i k).mpr e,⟨k,rfl⟩,_,b,j,rfl⟩

theorem terminates (a : available p) :
    ∃ m, ¬launch p (solid m) (solid m) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨m,b⟩ := Parity.ceil (fun k => Nova.limit ((k+1)*(k+1))) (List.range l)
  refine ⟨m,fun v => ?_⟩
  obtain ⟨k,q,e⟩ := (projected _).mp v
  exact Nat.not_le_of_lt (b k (List.mem_range.mpr (h k q))) e

theorem chargeAt {w : Nat} (h : 32 ≤ w) (t : printAt depth p)
    (a : available p) (v : occurs p k) :
    tower (Nova.limit ((k+1)*(k+1)) + 2) (spark ((spectrum w).length + w)) <
    prime (spectrum w) w := by
  have c := written (Nat.le_trans (by decide : 25 ≤ 32) h) (printedRow t enough) (time h)
  exact charge (m:=Nova.limit ((k+1)*(k+1))+1) c (terminates a)
    (fun i e => (projected i).mpr ⟨k,v,Nat.le_of_lt_succ e⟩) w
end
end Canopy.Bridge

/- CanopyCapital -/
namespace TreeColors
set_option exponentiation.threshold 512
open ArrowRows Canopy
noncomputable section
attribute [local irreducible] hundredThirdEntry hundredFourthEntry Canopy.fuel Canopy.reserve
  Canopy.spectrum Nova.limit Galleries.depth Galleries.backgrounds Galleries.swatches
  Canopy.duration Canopy.instruments Canopy.prime

theorem hundredFourthIgnition :
    ∃ y, hundredThirdEntry ≤ y ∧
      Canopy.tower (Nova.limit y+2) 1 < Canopy.fuel 3 := by
  obtain ⟨p,k,t,a,r,u⟩ := Canopy.Bridge.fullRow
  have e := Canopy.Bridge.chargeAt (w:=Canopy.fuel 2) (p:=p) (k:=k) Canopy.awake t a r
  refine ⟨_,u,?_⟩
  have h := Nat.lt_of_le_of_lt
    (tower_order _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (lit.tall _))) e
  rw [show (3 : Nat) = 2+1 from rfl,Canopy.fuel]
  exact h

theorem hundredFourthScale {p x} (a : Chime.fast p) (h : 256 ≤ x) :
    2 * Zenith.flight p x < Nova.tune p x := Nova.stronger a h
namespace Summit

def rank104 := Nova.tune (step (count rank103))

theorem provision104 {x} (w : fits x hundredThirdEntry) :
    2^(step (count rank104) x) < reserve 0 := by
  obtain ⟨y,a,h⟩ := hundredFourthIgnition
  have e : 2^(step (count rank104) x) < Nova.limit y :=
    Nova.measure ⟨w.1,Nat.le_trans w.2 a⟩
  have v := Nat.le_trans (Nat.le_add_right (Nova.limit y) 2) (tower_high _ 1)
  exact Nat.lt_trans (Nat.lt_of_lt_of_le e v) (Nat.lt_trans h funded_start)
end Summit
end
end TreeColors

/- CanopyLogic -/
namespace Canopy.Witness
open Classical
noncomputable section

def no (p : Net) := Net.deny p p

def both (p q : Net) := no (.deny p q)

def someNat (i : Nat) (q : Net) := Net.hide 0 i q

def allNat (i : Nat) (q : Net) := no (someNat i (no q))

def someMap (i : Nat) (q : Net) := Net.hide 1 i q

def store (s : Frame) (i v : Nat) := setPort s 0 i v

def input (s : Frame) (i : Nat) (f : Scale) := setPort s 1 i f

def fn (s : Frame) (i : Nat) : Scale := s 1 i
variable {u : Scale} {p q : Net} {s : Frame} {i j k v : Nat} {f : Scale}

theorem not_iff : signal u (no p) s ↔ ¬signal u p s := by
  change (¬ (_ ∧ _)) ↔ _
  exact not_congr (iff_of_eq (and_self _))

theorem both_iff : signal u (both p q) s ↔ signal u p s ∧ signal u q s := by
  rw [both,not_iff,signal,not_not]

theorem exists_iff : signal u (someNat i q) s ↔ ∃ n : Nat, signal u q (store s i n) := Iff.rfl

theorem forall_iff : signal u (allNat i q) s ↔ ∀ n : Nat, signal u q (store s i n) := by
  simp only [allNat,not_iff,exists_iff,not_exists,not_not]

theorem map_iff : signal u (someMap i q) s ↔ ∃ g : Scale, signal u q (input s i g) := Iff.rfl

theorem read_after : signal u (.after i j) s ↔ natWire s i + 1 = natWire s j := Iff.rfl

theorem read_mul : signal u (.product i j k) s ↔ natWire s i * natWire s j = natWire s k := Iff.rfl

theorem read_add : signal u (.sum i j k) s ↔ natWire s i + natWire s j = natWire s k := Iff.rfl

theorem read_call : signal u (.apply 0 k i j) s ↔ fn s k (natWire s i) = natWire s j := Iff.rfl

theorem read_probe : signal u (.probe i j) s ↔ u (natWire s i) = natWire s j := Iff.rfl

theorem value_store (s i v j) : natWire (store s i v) j = if j = i then v else natWire s j := by
  by_cases h : j = i <;> simp [store,setPort,natWire,h] <;> rfl

theorem value_input : natWire (input s i f) j = natWire s j := rfl

theorem map_store : fn (store s i v) j = fn s j := rfl

theorem map_input (s i f j) : fn (input s i f) j = if j = i then f else fn s j := by
  by_cases h : j = i <;> simp [fn,input,setPort,h] <;> rfl
end
end Canopy.Witness

/- CanopyLookup -/
namespace Canopy.Witness
open Classical
noncomputable section

/-- A two-dimensional table addressed by the pairing injection. -/
def table (i j k : Nat) : Net :=
  someNat 20 (both (.sum i j 20)
    (someNat 21 (both (.product 20 20 21)
      (someNat 22 (both (.sum 21 i 22) (.apply 0 0 22 k))))))

theorem lookup {u s i j k} (hi : i < 20) (hj : j < 20) (hk : k < 20) :
    signal u (table i j k) s ↔ fn s 0 (pack (natWire s i) (natWire s j)) = natWire s k := by
  have a : i ≠ 20 := by omega
  have b : i ≠ 21 := by omega
  have c : i ≠ 22 := by omega
  have d : k ≠ 20 := by omega
  have e : k ≠ 21 := by omega
  have f : k ≠ 22 := by omega
  have g : j ≠ 20 := by omega
  simp [table,exists_iff,both_iff,read_add,read_mul,read_call,value_store,
    map_store,a,b,c,d,e,f,g,pack]
end
end Canopy.Witness

/- CanopyRecurrence -/
namespace Canopy.Witness
open Classical
noncomputable section

def rowZero := allNat 6 (someNat 7 (both (.product 3 6 7) (table 4 6 7)))

def colZero := allNat 6 (someNat 7 (both (.after 6 7) (table 7 4 5)))

def nextCell :=
  allNat 6 (allNat 7 (someNat 8 (both (.after 6 8)
    (someNat 9 (both (.after 7 9)
      (someNat 10 (both (table 8 7 10)
        (someNat 11 (both (table 6 10 11) (table 8 9 11))))))))))

def recurrence (a : Nat) (f : Scale) :=
  (∀ j, f (pack 0 j) = a*j) ∧
  (∀ i, f (pack (i+1) 0) = 1) ∧
  ∀ i j, f (pack (i+1) (j+1)) = f (pack i (f (pack (i+1) j)))

def rules := both rowZero (both colZero nextCell)
variable {s : Frame} {u : Scale}

theorem rowRead : signal u rowZero s ↔
    ∀ j, fn s 0 (pack (natWire s 4) j) = natWire s 3*j := by
  simp (disch := decide) [rowZero,forall_iff,exists_iff,both_iff,read_mul,lookup,
    map_store,value_store]

theorem columnRead : signal u colZero s ↔
    ∀ i, fn s 0 (pack (i+1) (natWire s 4)) = natWire s 5 := by
  simp (disch := decide) [colZero,forall_iff,exists_iff,both_iff,read_after,lookup,
    map_store,value_store]

theorem nextRead : signal u nextCell s ↔
    ∀ i j, fn s 0 (pack (i+1) (j+1)) = fn s 0 (pack i (fn s 0 (pack (i+1) j))) := by
  simp (disch := decide) [nextCell,forall_iff,exists_iff,both_iff,read_after,lookup,
    map_store,value_store]

def giant := someNat 3 (both (.probe 0 3) (someNat 5 (both (.after 4 5)
  (someMap 0 (both rules (table 3 3 1))))))

theorem giantRead {n x} : accepts u giant n x ↔
    ∃ f, recurrence (u n) f ∧ f (pack (u n) (u n)) = x := by
  have z : natWire (initial n x (x+1)) 4 = 0 := rfl
  have t : natWire (initial n x (x+1)) 0 = n := rfl
  have v : natWire (initial n x (x+1)) 1 = x := rfl
  simp (disch := decide) [accepts,giant,exists_iff,both_iff,read_probe,read_after,
    map_iff,rules,rowRead,columnRead,nextRead,lookup,value_store,value_input,
    map_input,z,t,v,recurrence]
end
end Canopy.Witness

/- CanopyArrows -/
namespace Canopy.Witness
open TreeColors Classical
noncomputable section

def unpair (n : Nat) : Nat × Nat := epsilon fun z => pack z.1 z.2 = n

theorem inverse (i j) : unpair (pack i j) = (i,j) := by
  have h : ∃ z : Nat × Nat, pack z.1 z.2 = pack i j := ⟨(i,j),rfl⟩
  have a := unpack.mp (epsilon_spec h)
  exact Prod.ext a.1 a.2

def diagram (a n : Nat) := arrows a (unpair n).1 (unpair n).2

theorem atCell (a i j) : diagram a (pack i j) = arrows a i j := by
  rw [diagram,inverse]

theorem possible (a : Nat) : recurrence a (diagram a) := by
  unfold recurrence
  simp only [atCell]
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem forced {f a} (h : recurrence a f) (i j) :
    f (pack i j) = arrows a i j := by
  induction i generalizing j with
  | zero => exact h.1 j
  | succ i ih =>
    induction j with
    | zero => exact h.2.1 i
    | succ j u =>
      rw [h.2.2 i j,u,ih]
      rfl

def K (n : Nat) := arrows n n n

theorem knuth (u : Scale) : computes u giant (fun n => K (u n)) := by
  intro n i
  rw [giantRead]
  exact ⟨fun ⟨_,a,d⟩ => d.symm.trans (forced a _ _),
    fun e => ⟨_,possible _,(atCell _ _ _).trans e.symm⟩⟩
end
end Canopy.Witness

/- CanopySize -/
namespace Canopy.Witness
noncomputable section

theorem space {k : Nat} (a : 16 ≤ k) : (k+k)*(k+k)+k ≤ 2^k := by
  induction a with
  | refl => decide
  | @step i h ih =>
    rw [Nat.pow_succ]
    have lo : 1 ≤ i := Nat.le_trans (by decide : 1 ≤ 16) h
    have n := Nat.mul_le_mul_right i h
    simp only [Nat.add_mul,Nat.mul_add,Nat.succ_mul,Nat.mul_succ] at ih ⊢
    omega

def joinCost (i j : Nat) := max i j + 5

theorem fits {x y i j} (h : x ≤ tower i 1) (q : y ≤ tower j 1) :
    pack x y ≤ tower (joinCost i j) 1 := by
  let k := tower (max i j + 4) 1
  have d : 16 ≤ k := Nat.le_trans (by decide : 16 ≤ tower 4 1)
    (more_height (Nat.le_add_left _ _) 1)
  have l : x ≤ k := Nat.le_trans h (more_height (by omega) 1)
  have r : y ≤ k := Nat.le_trans q (more_height (by omega) 1)
  exact Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add l r) (Nat.add_le_add l r)) l) (space d)

def height : Net → Nat
  | .equal d i j => joinCost 0 (joinCost d (joinCost i j))
  | .apply d f i j => joinCost 1 (joinCost d (joinCost f (joinCost i j)))
  | .after i j => joinCost 2 (joinCost i j)
  | .sum i j k => joinCost 3 (joinCost i (joinCost j k))
  | .product i j k => joinCost 4 (joinCost i (joinCost j k))
  | .probe i j => joinCost 5 (joinCost i j)
  | .deny p q => joinCost 6 (joinCost (height p) (height q))
  | .hide d i p => joinCost 7 (joinCost d (joinCost i (height p)))
  | .access d i j k p => joinCost 8 (joinCost d (joinCost i (joinCost j (joinCost k (height p)))))

theorem lengthBound (q) : port q ≤ tower (height q) 1 := by
  induction q <;> simp only [height,port] <;>
    repeat' first | assumption | apply fits | exact tower_high _ _
end
end Canopy.Witness

/- CanopyAddresses -/
namespace Canopy.Witness
open TreeColors
noncomputable section
set_option exponentiation.threshold 512

set_option maxRecDepth 3072 in
theorem knuthAddress : height (advance giant) = 532 := by decide +kernel
attribute [local irreducible] reserve fuel Nova.limit TreeColors.hundredThirdEntry

theorem range {q : Net} (h : height (advance q) ≤ 2^512) :
    port (advance q)+1 ≤ reserve 0 := by
  obtain ⟨y,a,v⟩ := hundredFourthIgnition
  have e : 2^512 ≤ 2^(ArrowRows.step (Summit.count Summit.rank104) hundredThirdEntry) :=
    Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_trans (Nat.mul_le_mul_left 2 hundredThirdLarge)
        (Nat.le_of_lt (Summit.rowDoubles Summit.rank104 hundredThirdLarge)))
  have z : 2^(ArrowRows.step (Summit.count Summit.rank104) hundredThirdEntry) < Nova.limit y :=
    Nova.measure ⟨hundredThirdLarge,a⟩
  have d := Nat.le_trans h (Nat.le_trans e (Nat.le_trans (Nat.le_of_lt z)
    (Nat.le_add_right _ 2)))
  exact Nat.lt_of_le_of_lt (Nat.le_trans (lengthBound _) (more_height d 1))
    (Nat.lt_trans v funded_start)

theorem fundedK : port (advance giant)+1 ≤ reserve 0 := by
  apply range
  rw [knuthAddress]
  exact Nat.le_trans (by decide : 532 ≤ 2^10) (Nat.pow_le_pow_right (by decide) (by decide))

theorem K_inflates {x} (h : 2 ≤ x) : x < K x :=
  (PlotScale.vertical h x).2 _ (Nat.le_trans (by decide) h)

theorem K_mono {x y} (h : 2 ≤ x) (a : x ≤ y) : K x ≤ K y :=
  Nat.le_trans (PlotScale.bases h a x _ _ a) (PlotScale.levels (Nat.le_trans h a) a y)

theorem reflectedK {b : Scale} (w : Growing b) (t : Tree) {n : Nat}
    (l : port (advance giant)+1 ≤ n) :
    K (run b t n) < run b (reflect b t) n := by
  have r := uniformly (t:=t) w (knuth _) l
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 3) (tower_high _ _)) r
end
end Canopy.Witness

/- CanopyIteration -/
namespace Canopy.Witness
open TreeColors
noncomputable section
variable {b : Scale} {n m x : Nat}

theorem K_repeat (h : 2 ≤ x) (i) : 2 ≤ repeatOp K i x := by
  induction i with
  | zero => exact h
  | succ i a => exact Nat.le_trans a (Nat.le_of_lt (K_inflates a))

theorem K_stage (w : Growing b) (l : port (advance giant)+1 ≤ n)
    (h : 2 ≤ x) (d : x ≤ b n) (i) :
    repeatOp K i x ≤ run b (stage b i) n := by
  induction i with
  | zero => exact d
  | succ i ih =>
    have e := Nat.lt_trans (reflectedK w (stage b i) l) (through w (stage b i) n)
    exact Nat.le_trans (K_mono (K_repeat h i) ih) (Nat.le_of_lt e)

theorem K_bound (w : Growing b) (l : port (advance giant)+1 ≤ n)
    (h : 2 ≤ x) (a : x ≤ n) :
    2 ^ repeatOp K x x < finish b n := by
  have d := Nat.lt_of_le_of_lt a (w.tall n)
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (K_stage w l h (Nat.le_of_lt d) x))
    (complete w d)
end
end Canopy.Witness

/- CanopyVictory -/
namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false
attribute [local irreducible] hundredThirdEntry hundredFourthEntry Canopy.reserve
namespace Summit

theorem measured104 {x} (w : fits x hundredThirdEntry) :
    2^(step (count rank104) x) < hundredFourthEntry := by
  have h := Nat.lt_trans (provision104 w) ((Canopy.raisedIncome Canopy.growing).tall _)
  unfold hundredFourthEntry Canopy.value
  exact h

theorem transfer104 {x} (w : fits x hundredThirdEntry) :
    fits (step (count rank104) x) hundredFourthEntry ∧
    step (count rank104) x < hundredFourthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured104 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank104 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem hundredFourthJump :
    repeatOp unit (Summit.count Summit.rank104 hundredThirdEntry) hundredThirdEntry < hundredFourthEntry :=
  (Summit.transfer104 ⟨hundredThirdLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredFourthWins : hundredThirdEntry < hundredFourthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredThirdLarge))
    (Fresh.single hundredThirdLarge PlotScale.hundredFourthJump)

theorem hundredFourthLarge : 256 ≤ hundredFourthEntry :=
  Nat.le_trans hundredThirdLarge (Nat.le_of_lt hundredFourthWins)
end
end TreeColors
