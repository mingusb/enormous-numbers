import Calculus


/- ColorSlots -/
namespace TreeColors
noncomputable section
namespace Slots
open Desk

inductive Expr where
  | tip
  | pair (a b : Expr)
open Expr

inductive Fits : Expr → Nat → Prop where
  | leaf {k} : 0 < k → Fits tip k
  | first {a b k} : Fits a k → Fits b (k-1) → Fits (pair a b) k
  | second {a b k} : Fits b k → Fits a (k-1) → Fits (pair a b) k

def need : Expr → Nat
  | tip => 1
  | pair a b =>
    if need a = need b then need a+1 else max (need a) (need b)

theorem positive (t : Expr) : 0 < need t := by
  induction t with
  | tip => exact Nat.zero_lt_one
  | pair a b ha hb => rw [need];split <;> omega

theorem exactNeed (t : Expr) (k) : Fits t k ↔ need t ≤ k := by
  induction t generalizing k with
  | tip =>
    exact ⟨fun p => by cases p with | leaf h => exact h, Fits.leaf⟩
  | pair a b u v =>
    have g := positive a
    have j := positive b
    rw [need]
    constructor
    · intro p
      cases p with
      | first l r =>
        have x := (u _).mp l
        have y := (v _).mp r
        split <;> omega
      | second r l =>
        have x := (u _).mp l
        have y := (v _).mp r
        split <;> omega
    intro p
    by_cases h : need b ≤ need a
    · apply Fits.first ((u _).mpr _) ((v _).mpr _) <;> split at p <;> omega
    apply Fits.second ((v _).mpr _) ((u _).mpr _) <;> split at p <;> omega

def branch (f : Rate) (n : Nat) (p : Cmd) (d i : Nat) :=
  ∃ k s, Run f p [n,d,i] ((k+1)::s)

inductive Draws (f : Rate) (n : Nat) (p : Cmd) : Nat → Nat → Expr → Prop where
  | leaf {d i} : ¬ branch f n p d i → Draws f n p d i tip
  | pair {d i a b} : branch f n p d i →
      Draws f n p (d+1) (2*i) a → Draws f n p (d+1) (2*i+1) b →
      Draws f n p d i (.pair a b)

theorem determined {f n p d i a} (h : Draws f n p d i a) :
    ∀ {b}, Draws f n p d i b → a = b := by
  induction h with
  | leaf h =>
    intro b z
    cases z with
    | leaf => rfl
    | pair e => exact False.elim (h e)
  | pair h _ _ l r =>
    intro b z
    cases z with
    | leaf e => exact False.elim (e h)
    | pair _ w t => rw [l w,r t]

def complete (f n k) :=
  ∀ p t, depth p ≤ 2*n → Draws f n p 0 0 t → Fits t k

def price (f n) := minimum (complete f n)

theorem enough (f n) :
    complete f n (price f n) ∧ ∀ k, complete f n k → price f n ≤ k := by
  let S (p : Cmd) (m : Nat) := ∃ a, Draws f n p 0 0 a ∧ need a = m
  have e (p x y) : S p x → S p y → x = y := by
    rintro ⟨a,u,rfl⟩ ⟨b,v,rfl⟩
    rw [determined u v]
  obtain ⟨b,j⟩ := Machine.boundOn (pool (2*n)) S e
  apply minimumSpec
  exact ⟨b,fun p t w h => (exactNeed t b).mpr (j p (covers w) _ ⟨t,h,rfl⟩)⟩

def full : Nat → Expr
  | 0 => tip
  | k+1 => pair (full k) (full k)

theorem fullNeed (k) : need (full k) = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [full,need,ih]

def test (p : Cmd) := Cmd.seq (.call p) (.seq .swap .sub)

theorem opens {n f p v} (a : Solves f p n v) (d i) :
    branch f n (test p) d i ↔ d < v := by
  have r : Run f (test p) [n,d,i] [v-d,i] :=
    .seq (.call a) (.seq .swap .sub)
  constructor
  · rintro ⟨k,s,u⟩
    have e := (List.cons.inj (unique r u)).1
    omega
  intro h
  refine ⟨v-d-1,[i],?_⟩
  rw [show v-d-1+1=v-d by omega]
  exact r

theorem generate {n f p v} (a : Solves f p n v)
    (k d i) (h : d+k=v) : Draws f n (test p) d i (full k) := by
  induction k generalizing d i with
  | zero => exact .leaf (fun u => (Nat.not_lt_of_ge (by omega)) ((opens a d i).mp u))
  | succ k ih =>
    exact .pair ((opens a d i).mpr (by omega)) (ih _ _ (by omega)) (ih _ _ (by omega))

theorem strict : Summit.Lift price := by
  intro f n h p v l a
  have u := (enough f n).1 _ _ (by simp only [test,depth];omega)
    (generate a v 0 0 (by omega))
  have k := (exactNeed _ _).mp u
  rwa [fullNeed] at k
end Slots
end
end TreeColors

/- ColorBlueprints -/
namespace TreeColors
open Classical
noncomputable section
namespace Blueprints
open Levels Desk

def splitAt (h : Rate) (p : Cmd) (s : List Nat) :=
  ∃ k t, Run h p (s.length::(s++[0])) ((k+1)::t)

inductive Writes (h : Rate) (p : Cmd) : List Nat → Plan → Prop where
  | bud {s} : ¬ splitAt h p s → Writes h p s .bud
  | fan {s a} : splitAt h p s →
      (∀ i, Writes h p (s++[i]) (a i)) → Writes h p s (.fan a)

theorem uniquePlan {h p s t} (a : Writes h p s t) :
    ∀ {u}, Writes h p s u → t = u := by
  induction a with
  | bud a =>
    intro u b
    cases b with
    | bud => rfl
    | fan z => exact False.elim (a z)
  | fan z _ ih =>
    intro u b
    cases b with
    | bud a => exact False.elim (a z)
    | fan _ e => exact congrArg Plan.fan (funext (fun i => ih i (e i)))

def plan (h p) :=
  if e : ∃ t, Writes h p [] t then choose e else Plan.bud

theorem reads {h p t} (a : Writes h p [] t) : plan h p = t := by
  have w : ∃ t, Writes h p [] t := ⟨_,a⟩
  rw [plan,dite_eq_left w]
  exact uniquePlan (choose_spec w) a
end Blueprints
end
end TreeColors

/- ColorCouncil -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk
variable {A : Type}

def elect (u : Nat → A → Prop) (n : Nat) (g : A → Nat) :=
  peak (fun v => ∃ a, u n a ∧ g a = v)

def assemble (u : Nat → A → Prop) (X : A → Engine) : Engine :=
  fun T U f n => elect u (f n+1) (fun a => amplify (X a T) U f n)

def assess (u : Nat → A → Prop) (Y : A → Gauge) : Gauge :=
  fun P B x d => elect u (span x d) (fun a => reflect (Y a P) B x d)

structure Menu (u : Nat → A → Prop) : Prop where
  includeOne : ∀ n, 0 < n → ∃ a, u n a
  extendsTo : ∀ {m n a}, m ≤ n → u m a → u n a
  bounded : ∀ n (g : A → Nat), ∃ b, ∀ a, u n a → g a ≤ b
variable {u : Nat → A → Prop} {X : A → Engine} {Y : A → Gauge}

theorem Menu.result (e : Menu u) {n} (l : 0 < n) (g : A → Nat) :
    Peak (fun v => ∃ a, u n a ∧ g a = v) (elect u n g) := by
  obtain ⟨b,p⟩ := e.bounded n g
  obtain ⟨a,h⟩ := e.includeOne n l
  apply hasPeak (b:=b) _ ⟨_,a,h,rfl⟩
  rintro v ⟨c,w,rfl⟩
  exact p c w

theorem Menu.wins (e : Menu u) {n} (l : 0 < n) (g : A → Nat) {a}
    (h : u n a) : g a ≤ elect u n g := (e.result l g).2 _ ⟨a,h,rfl⟩

theorem allEngines (e : Menu u) (r : ∀ a, Improves (X a) (Y a)) :
    Improves (assemble u X) (assess u Y) := by
  have z (a) {T P} (t : Sound T P) := faster ((r a).preserves t)
  constructor
  · intro T P t
    constructor
    · intro U B q
      constructor
      · intro f n h p v w b
        obtain ⟨a,k⟩ := e.includeOne (f n+1) (Nat.succ_pos _)
        exact Nat.lt_of_lt_of_le (((z a t).valid q).lifts f h w b)
          (e.wins (Nat.succ_pos _) (fun c => amplify (X c T) U f n) k)
      · intro x h d
        obtain ⟨a,k⟩ := e.includeOne (span x d) (Nat.succ_pos _)
        exact Nat.lt_of_lt_of_le (((z a t).valid q).grows x h d)
          (e.wins (Nat.succ_pos _) (fun c => reflect (Y c P) B x d) k)
      intro x d f h m y l
      obtain ⟨a,k,b⟩ := (e.result (n:=span x d) (Nat.succ_pos _)
        (fun c => reflect (Y c P) B x d)).1
      have j : span x d ≤ f y+1 := Nat.le_trans (limitVal h m l) (Nat.le_succ _)
      have w : reflect (Y a P) B x d = assess u Y P B x d := b
      rw [← w]
      exact Nat.lt_of_lt_of_le (((z a t).valid q).tracks h m y l)
        (e.wins (Nat.succ_pos _) (fun c => amplify (X c T) U f y) (e.extendsTo j k))
    · intro U a f n h j p v l b
      obtain ⟨c,k⟩ := e.includeOne (f n+1) (Nat.succ_pos _)
      exact Nat.lt_of_lt_of_le ((z c t).fast a f h j l b)
        (e.wins (Nat.succ_pos _) (fun i => amplify (X i T) U f n) k)
    intro B a x h d
    obtain ⟨c,k⟩ := e.includeOne (span x d) (Nat.succ_pos _)
    exact Nat.le_trans ((z c t).cover a h d)
      (e.wins (Nat.succ_pos _) (fun i => reflect (Y i P) B x d) k)
  · intro T P t U a f n h j p v l b
    obtain ⟨c,k⟩ := e.includeOne (f n+1) (Nat.succ_pos _)
    have w := (r c).preserves t
    exact Nat.lt_of_lt_of_le (Nat.lt_trans ((r c).outruns t a f h j l b)
      (Outruns.more (leap w) a f h j))
      (e.wins (Nat.succ_pos _) (fun i => amplify (X i T) U f n) k)
  intro T P t B a x h d
  obtain ⟨c,k⟩ := e.includeOne (span x d) (Nat.succ_pos _)
  have w := (r c).preserves t
  exact Nat.lt_of_lt_of_le (Nat.lt_trans ((r c).taller t a h d)
    (leapMeter (Sound.advances w) a h d))
    (e.wins (Nat.succ_pos _) (fun i => reflect (Y i P) B x d) k)

def short (n : Nat) (p : Cmd) := depth p ≤ n

theorem shortMenu : Menu short := by
  constructor
  · exact fun _ h => ⟨.ask,h⟩
  · exact fun h l => Nat.le_trans l h
  intro n g
  obtain ⟨b,a⟩ := Machine.boundOn (pool n) (fun p i => g p = i)
    (fun _ _ _ x y => x.symm.trans y)
  exact ⟨b,fun p w => a p (covers w) _ rfl⟩
end Levels
end
end TreeColors

/- ColorArboretum -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk Blueprints

def planned (f : Rate) (X : Engine) (p : Cmd) := (plan f p).act X

def indexed (f : Rate) (Y : Gauge) (p : Cmd) := (plan f p).read Y

def engine85 := assemble short (planned Freight.run engine84)

def gauge85 := assess short (indexed Freight.run gauge84)

def control85 := engine85 control84

def meter85 := gauge85 meter84

theorem plannedOK {X Y} (e : Improves X Y) (f p) :
    Improves (planned f X p) (indexed f Y p) :=
  (plan f p).builds.gives e

theorem imp85 : Improves engine85 gauge85 :=
  allEngines shortMenu (plannedOK imp84 Freight.run)

theorem sound85 : Sound control85 meter85 := imp85.preserves sound84
end Levels
namespace Slots

def run := Levels.control85 price Freight.run
end Slots
namespace Summit
open Levels

def rank85 : Rate := fun x => meter85 one x (rank84 x)

theorem floor85 : Track rank85 Slots.run :=
  track (sound85.valid (basic Slots.strict)) floor84
end Summit
end
end TreeColors

/- ColorExchange -/
namespace TreeColors
open Classical
noncomputable section
namespace Exchange
open Desk

def code (p : Cmd) := Alphabet.pair (depth p) ((pool (depth p)).idxOf p)

def address (p : Cmd) (x : Nat) := 2*Alphabet.pair (code p) x+1

theorem uniqueCode {p q} (h : code p = code q) : p = q := by
  obtain ⟨a,b⟩ := Alphabet.pairInj h
  rw [a] at b
  have l := List.idxOf_lt_length_iff.mpr (covers (Nat.le_refl (depth p)))
  rw [a] at l
  have g := List.idxOf_lt_length_iff.mpr (covers (Nat.le_refl (depth q)))
  have eq := congrArg (fun i => (pool (depth q))[i]?) b
  simp only [List.getElem?_eq_getElem l,List.getElem?_eq_getElem g,
    List.getElem_idxOf] at eq
  exact Option.some.inj eq

theorem uniqueAddress {p q x y} (e : address p x = address q y) :
    p = q ∧ x = y := by
  unfold address at e
  obtain ⟨u,g⟩ := Alphabet.pairInj (show Alphabet.pair (code p) x = Alphabet.pair (code q) y
    by omega)
  exact ⟨uniqueCode u,g⟩

def hub (f : Rate) (R : Cmd → Rate) (i : Nat) :=
  if i%2=0 then f (i/2)
  else if a : ∃ u : Cmd × Nat, address u.1 u.2 = i then
    R (choose a).1 (choose a).2
  else 0

theorem base (f R x) : hub f R (x*2) = f x := by simp [hub]

theorem lookup (f R p x) : hub f R (address p x) = R p x := by
  have w : ∃ u : Cmd × Nat, address u.1 u.2 = address p x := ⟨(p,x),rfl⟩
  have k : ¬address p x % 2 = 0 := by unfold address;omega
  rw [hub,ite_eq_right k,dite_eq_left w]
  obtain ⟨u,v⟩ := uniqueAddress (choose_spec w)
  rw [u,v]

def fetch := Cmd.seq (raise .inc) .ask

theorem fetches (f R x) : Solves (hub f R) fetch x (f x) := by
  have e : Solves (hub f R) fetch x (hub f R (x*2)) :=
    .seq (timesTwo _ x) .ask
  rwa [base] at e
end Exchange
end
end TreeColors

/- ColorJoint -/
namespace TreeColors
noncomputable section
namespace Levels
open Exchange Summit Desk

/-- The additional rules available at odd addresses can themselves
depend on the operator and the incoming oracle. -/
abbrev Library := Operator → Rate → Cmd → Rate

def calls (H : Library) (U : Operator) (f : Rate) := hub f (H U f)

def seasons (H : Library) (U : Operator) (f : Rate) (n : Nat) :=
  U (calls H U f) n + 1

def react (H : Library) (T : Rule) : Rule :=
  fun U f n => repeatOp (T U) (seasons H U f n) f n

def useScale (P : Meter) : Meter := fun B => sweep (P B)
variable {H : Library} {T : Rule} {P : Meter} {U : Operator}

theorem seasonsLong (w : Lift U) (H f) {n} (h : 256 ≤ n) :
    f n + 1 < seasons H U f n := by
  exact Nat.succ_lt_succ
    (w (calls H U f) h (Nat.le_trans (by decide : depth fetch ≤ 256) h)
      (fetches f (H U f) n))

theorem overSingle (t : Sound T P) (H) : Outruns (react H T) T := by
  intro U w f n h z p v l a
  have r := seasonsLong w H f h
  exact Nat.lt_of_lt_of_le (t.acts w (T U f) h l a)
    (climbing (t.acts w) h f (by omega : 2 ≤ seasons H U f n))

theorem retain (t : Sound T P) (H) : Sound (react H T) (useScale P) := by
  constructor
  · intro U B e
    have r := t.valid e
    refine ⟨fun f => many (b:=seasons H U f) r.lifts
      (fun n _ => Nat.succ_le_succ (Nat.zero_le _)),
      (unfoldRoom r).grows,?_⟩
    intro x d f h a y l
    exact Nat.lt_of_lt_of_le ((unfoldRoom r).tracks h a y l)
      (climbing r.lifts (Nat.le_trans h l) f (Nat.le_of_lt (seasonsLong e.lifts H f
        (Nat.le_trans h l))))
  · intro U u f n h j p v l a
    exact Nat.lt_trans (t.fast u f h j l a) (Outruns.more (overSingle t H) u f h j)
  intro B u x h d
  exact Nat.le_trans (t.cover u h d)
    (Nat.le_of_lt (sweepHigher (Taller.preserve t.advances u) h d))
end Levels
end
end TreeColors

/- ColorNetworked -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk Blueprints Exchange

def agenda (X : Engine) (T : Rule) : Library :=
  fun U f p => planned f X p T U f

def mobilize (X : Engine) : Engine := fun T => react (agenda X T) (X T)

def fuel (Y : Gauge) : Gauge := fun P => useScale (Y P)

theorem mobile : Builds mobilize fuel := by
  constructor
  · intro X Y e
    constructor
    · intro T P t
      exact retain (e.preserves t) _
    · intro T P t U u f n h z p v l a
      exact Nat.lt_trans (e.outruns t u f h z l a)
        (Outruns.more (overSingle (e.preserves t) _) u f h z)
    intro T P t B b x h d
    exact Nat.lt_trans (e.taller t b h d)
      (sweepHigher (Taller.preserve (e.preserves t).advances b) h d)
  · intro X Y T P e t
    exact overSingle (e.preserves t) _
  intro X Y T P e t B b x h d
  exact sweepHigher (Taller.preserve (e.preserves t).advances b) h d

def engine86 := mobilize engine85

def gauge86 := fuel gauge85

def control86 := engine86 control85

def meter86 := gauge86 meter85

theorem imp86 : Improves engine86 gauge86 := mobile.gives imp85

theorem sound86 : Sound control86 meter86 := imp86.preserves sound85

def directory := calls (agenda engine85 control85)
end Levels
end
end TreeColors

/- ColorInfill -/
namespace TreeColors
noncomputable section
namespace Infill
open Desk

def gap (m a b c d : Nat) :=
  0 < b ∧ b ≤ m ∧ 0 < d ∧ d ≤ m ∧ a*d < b*c

def fits (a b c d u v : Nat) := 0 < v ∧ a*v < b*u ∧ d*u < c*v

def coversAll (m k : Nat) :=
  ∀ a b c d, gap m a b c d → ∃ u v, v ≤ k ∧ fits a b c d u v

def enough (f n k) := ∀ m, Spectrum f n m → coversAll m k

def price (f n) := minimum (enough f n)
variable {m a b c d u v k : Nat}

theorem mediant (p : gap m a b c d) : fits a b c d (a+c) (b+d) := by
  obtain ⟨w,_,_,_,l⟩ := p
  unfold fits
  simp only [Nat.mul_add, Nat.mul_comm b a,Nat.mul_comm b c,Nat.mul_comm d a,
    Nat.mul_comm d c]
  rw [Nat.mul_comm b c] at l
  omega

theorem equalDenom (h : 0 < b) (e : a*b < b*c) :
    fits a b c b (a+a/b+1) (b+1) := by
  have p := Nat.div_add_mod a b
  have q := Nat.mod_lt a h
  rw [Nat.mul_comm b c] at e
  have l := Nat.lt_of_mul_lt_mul_right e
  have g := Nat.mul_le_mul_right (b+1) l
  rw [Nat.mul_succ,Nat.succ_mul,Nat.mul_succ] at g
  unfold fits
  simp only [Nat.mul_succ,Nat.mul_add,Nat.mul_comm b a]
  omega

theorem smallest (h : b*c=a*d+1) (q : fits a b c d u v) :
    b+d ≤ v := by
  obtain ⟨_,p,r⟩ := q
  have i := Nat.mul_le_mul_left d p
  have j := Nat.mul_le_mul_left b r
  have g := congrArg (fun z => z*v) h
  change (b*c)*v=(a*d+1)*v at g
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc] at g
  rw [Nat.mul_succ,Nat.mul_left_comm d a,Nat.mul_left_comm d b] at i
  rw [Nat.mul_succ] at j
  omega

theorem sharp (p : 2 ≤ m) : coversAll m k ↔ 2*m ≤ k+1 := by
  constructor
  · intro h
    have e : gap m 1 m 1 (m-1) := by simp only [gap,Nat.one_mul,Nat.mul_one]; omega
    obtain ⟨u,v,l,r⟩ := h _ _ _ _ e
    have w := smallest (by simp only [Nat.one_mul,Nat.mul_one];omega) r
    omega
  intro h a b c d q
  by_cases w : b=d
  · subst d
    exact ⟨_,_,by have := q.2.1;omega,equalDenom q.1 q.2.2.2.2⟩
  exact ⟨_,_,by unfold gap at q;omega,mediant q⟩

theorem available (f n) : enough f n (price f n) ∧ ∀ k, enough f n k → price f n ≤ k := by
  obtain ⟨z,w⟩ := Desk.bounded f n
  apply minimumSpec
  refine ⟨2*z,?_⟩
  intro m h a b c d l
  have g := w m h
  exact ⟨_,_,by unfold gap at l;omega,mediant l⟩

theorem strict : Summit.Lift price := by
  intro f n h p v d t
  have a : Spectrum f n (v+1+1) := ⟨.seq (.seq p .inc) .inc,
    by simp only [depth];omega,.seq (.seq t .inc) .inc⟩
  have u := (sharp (by omega : 2 ≤ v+1+1)).mp ((available f n).1 _ a)
  omega
end Infill
end
end TreeColors

/- ColorResolution -/
namespace TreeColors
noncomputable section
namespace Infill

def run := Levels.control86 price Slots.run
end Infill
namespace Summit
open Levels

def rank86 : Rate := fun x => meter86 one x (rank85 x)

theorem floor86 : Track rank86 Infill.run :=
  track (sound86.valid (basic Infill.strict)) floor85
end Summit
end
end TreeColors

/- ColorDrops -/
namespace TreeColors
noncomputable section
namespace Drops
open Desk

inductive Can : Nat → Nat → Nat → Prop where
  | done {e t} : Can e t 0
  | test {e t a b} : Can e t a → Can (e+1) t b → Can (e+1) (t+1) (a+b+1)

def reach : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | e+1, t+1 => reach e t + reach (e+1) t + 1

theorem limit {e t m} (p : Can e t m) : m ≤ reach e t := by
  induction p with
  | done => exact Nat.zero_le _
  | test _ _ i j => rw [reach];omega

theorem feasible {e t m} (a : m ≤ reach e t) : Can e t m := by
  induction t generalizing e m with
  | zero =>
    have z : reach e 0 = 0 := by cases e <;> rfl
    rw [show m=0 by omega]
    exact .done
  | succ t ih =>
    cases e with
    | zero =>
      have z : m=0 := Nat.eq_zero_of_le_zero a
      rw [z];exact .done
    | succ e =>
      by_cases l : m=0
      · rw [l];exact .done
      let x := min (m-1) (reach e t)
      let y := m-1-x
      rw [reach] at a
      have h : x ≤ reach e t := Nat.min_le_right _ _
      have g : y ≤ reach (e+1) t := by unfold y x;omega
      rw [show m=x+y+1 by unfold x y;omega]
      exact .test (ih h) (ih g)

theorem binary (e t) : reach e t < 2^t := by
  induction t generalizing e with
  | zero => cases e <;> exact Nat.zero_lt_one
  | succ t ih =>
    cases e with
    | zero => rw [reach];exact Nat.pow_pos (by decide)
    | succ e =>
      have l := ih e
      have u := ih (e+1)
      rw [reach,Nat.pow_succ]
      omega

theorem single (e t) : t ≤ reach (e+1) t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => rw [reach];omega

def coversAll (f n t) := ∀ m, Spectrum f n m → Can (n+1) t m

def price (f n) := minimum (coversAll f n)

theorem optimal (f n) :
    coversAll f n (price f n) ∧ ∀ k, coversAll f n k → price f n ≤ k := by
  obtain ⟨b,h⟩ := bounded f n
  exact minimumSpec ⟨b,fun m a => feasible (Nat.le_trans (h m a) (single n b))⟩

theorem towers {f n p v} (h : 256 ≤ n) (l : depth p ≤ n) (r : Solves f p n v) :
    Spectrum f n (2^v) := by
  let prep := Cmd.seq .dup (.seq (.call (.seq .reset .inc)) .swap)
  let loop := Cmd.seq (.loop (body (raise .inc))) .del
  have z : depth (Cmd.seq prep loop) ≤ 32 := by decide
  have a : Run f prep [v] [v,1] := .seq .dup (.seq (.call (.seq .reset .inc)) .swap)
  let double := fun x : Nat => x*2
  have b : Run f loop [v,1] [repeatOp double v 1] :=
    .seq (cycling (g:=double) (timesTwo f) _ _) .del
  have w (k) : repeatOp double k 1 = 2^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [repeatOp,ih,Nat.pow_succ]
  rw [w v] at b
  exact ⟨.seq p (.seq prep loop),by change max (depth p) (depth (.seq prep loop))+1 ≤ 2*n;omega,
    .seq r (.seq a b)⟩

theorem strict : Summit.Lift price := by
  intro f n h p v d a
  have r := limit ((optimal f n).1 _ (towers h d a))
  have e := binary (n+1) (price f n)
  exact Nat.lt_of_not_ge (fun l => Nat.not_le_of_gt (Nat.lt_of_le_of_lt r e)
    (Nat.pow_le_pow_right (by decide) l))
end Drops
end
end TreeColors

/- ColorArchives -/
namespace TreeColors
open Classical
noncomputable section
namespace Archives
open Desk Exchange Levels Blueprints

def answer (f p n) :=
  if e : ∃ y, Solves f p n y then choose e + 1 else 0

def table (f : Rate) := hub f (answer f)

theorem returned {f p n v} : table f (address p n) = v+1 ↔ Solves f p n v := by
  unfold table
  rw [lookup,answer]
  split
  · rename_i e
    constructor
    · intro q
      rw [← Nat.succ.inj q]
      exact choose_spec e
    intro z
    exact congrArg Nat.succ (List.cons.inj (unique (choose_spec e) z)).1
  rename_i m
  exact ⟨by omega,fun z => False.elim (m ⟨v,z⟩)⟩

theorem noAnswer {f p n} :
    table f (address p n) = 0 ↔ ¬∃ v, Solves f p n v := by
  unfold table
  rw [lookup,answer]
  split <;> simp_all

def archive (g : Rate) : Plan → Rate
  | .bud => table g
  | .fan c => table (hub g (fun p => archive g (c (depth p-1))))

def catalogue (G : Library) : Library :=
  fun U f p =>
    let g := calls G U f
    archive g (plan g p)
end Archives
end
end TreeColors

/- ColorTelescope -/
namespace TreeColors
noncomputable section
namespace Levels
open Desk Summit

abbrev Source := Operator → Rate → Rate

def launch (V : Source) (a : Nat → Rule) : Rule :=
  fun U f n => a (U (V U f) n + 1) U f n

def expands (V : Source) :=
  ∀ {U}, Lift U → ∀ f {n}, 256 ≤ n → f n < U (V U f) n
variable {a : Nat → Rule} {b : Nat → Meter} {V : Source}

theorem launchSound (r : Chain a b) (w : expands V) :
    Sound (launch V a) (traceAt b) := by
  constructor
  · intro U B e
    constructor
    · intro f n h p v l q
      exact ((r.works (U (V U f) n+1)).valid e).lifts f h l q
    · exact (r.sound.valid e).grows
    intro x d f h t y l
    have z : span x d ≤ U (V U f) y+1 :=
      Nat.le_trans (limitVal h t l) (Nat.le_succ_of_le (Nat.le_of_lt
        (w e.lifts f (Nat.le_trans h l))))
    exact weaken h (r.higher e.grows h d z)
      (((r.works (U (V U f) y+1)).valid e).tracks h t) y l
  · intro U u f n h z p v l q
    exact (r.works (U (V U f) n+1)).fast u f h z l q
  intro B e x h d
  exact r.sound.cover e h d

def boost (V : Source) (F : Maker) : Maker :=
  fun X T => launch V (fun k => repeatOp F k X T)

def liftGauge (G : ScaleMaker) : ScaleMaker :=
  fun Y P => traceAt (fun k => repeatOp G k Y P)
variable {F : Maker} {G : ScaleMaker} {X : Engine} {Y : Gauge}

theorem runOf (w : Builds F G) (e : Improves X Y) (k) :
    Improves (repeatOp F k X) (repeatOp G k Y) := by
  induction k with
  | zero => exact e
  | succ k ih => exact w.gives ih

theorem train (w : Builds F G) (e : Improves X Y) {T P} (t : Sound T P) :
    Chain (fun k => repeatOp F k X T) (fun k => repeatOp G k Y P) :=
  ⟨fun k => (runOf w e k).preserves t,
   fun k => w.further (runOf w e k) t,
   fun k => w.above (runOf w e k) t⟩

theorem boostOK (w : Builds F G) (q : expands V) :
    Builds (boost V F) (liftGauge G) := by
  constructor
  · intro X Y e
    constructor
    · intro T P t
      exact launchSound (train w e t) q
    · intro T P t U u f n h z p v l s
      exact (runOf w e (U (V U f) n+1)).outruns t u f h z l s
    intro T P t B z x h d
    exact (runOf w e (span x d)).taller t z h d
  · intro X Y T P e t U u f n h z p v l s
    exact Nat.lt_of_lt_of_le (w.further e t u f h z l s)
      ((train w e t).ascend u f h z (by omega : 1 ≤ U (V U f) n+1))
  intro X Y T P e t
  exact (train w e t).higherZero
end Levels
end
end TreeColors

/- ColorThresholds -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Exchange Archives Desk Blueprints

def source87 : Source := fun U f => hub (directory U f)
  (catalogue (agenda engine85 control85) U f)

theorem older87 (U f x) : source87 U f (x*2) = directory U f x := base _ _ _

theorem expands87 : expands source87 := by
  intro U w f n h
  have a : Solves (source87 U f) (.seq (raise .inc) fetch) n (f n) := by
    have r : Solves (source87 U f) (.seq (raise .inc) fetch) n (directory U f (n*2)) :=
      .seq (timesTwo _ _) (fetches _ _ _)
    rwa [show directory U f (n*2) = f n from base _ _ _] at r
  exact w _ h (Nat.le_trans (by decide : depth (.seq (raise .inc) fetch) ≤ 256) h) a

def engine87 := boost source87 mobilize engine86

def gauge87 := liftGauge fuel gauge86

def control87 := engine87 control86

def meter87 := gauge87 meter86

theorem imp87 : Improves engine87 gauge87 :=
  (boostOK mobile expands87).gives imp86

theorem sound87 : Sound control87 meter87 := imp87.preserves sound86
end Levels
namespace Drops

def run := Levels.control87 price Infill.run
end Drops
namespace Summit
open Levels

def rank87 : Rate := fun x => meter87 one x (rank86 x)

theorem floor87 : Track rank87 Drops.run :=
  track (sound87.valid (basic Drops.strict)) floor86
end Summit
end
end TreeColors

/- ColorSelfTest -/
namespace TreeColors
open Classical
noncomputable section
namespace OwnCode
open Desk Exchange

def decode (i : Nat) :=
  if w : ∃ p, code p = i then choose w else Cmd.reset

theorem back (p : Cmd) : decode (code p) = p := by
  have w : ∃ q, code q = code p := ⟨_,rfl⟩
  rw [decode,dite_eq_left w]
  exact uniqueCode (choose_spec w)

def bit (f : Rate) (i : Nat) :=
  if Solves f (decode i) i 0 then 1 else 0

inductive Time (f : Rate) : Cmd → Stack → Stack → Nat → Prop where
  | reset {s} : Time f .reset s [0] 1
  | ask {x s} : Time f .ask (x::s) (f x::s) 1
  | inc {x s} : Time f .inc (x::s) ((x+1)::s) 1
  | dec {x s} : Time f .dec (x::s) ((x-1)::s) 1
  | dup {x s} : Time f .dup (x::s) (x::x::s) 1
  | del {x s} : Time f .del (x::s) s 1
  | swap {x y s} : Time f .swap (x::y::s) (y::x::s) 1
  | sub {x y s} : Time f .sub (x::y::s) ((y-x)::s) 1
  | seq {p q a b c i j} :
      Time f p a b i → Time f q b c j → Time f (.seq p q) a c (i+j+1)
  | call {p a b s i} : Time f p [a] [b] i → Time f (.call p) (a::s) (b::s) (i+1)
  | done {p s} : Time f (.loop p) (0::s) (0::s) 1
  | more {p a s b c i j} : Time f p ((a+1)::s) b i → Time f (.loop p) b c j →
      Time f (.loop p) ((a+1)::s) c (i+j+1)

theorem sound {f p s t k} (a : Time f p s t k) : Run f p s t := by
  induction a with
  | reset => exact .reset
  | ask => exact .ask
  | inc => exact .inc
  | dec => exact .dec
  | dup => exact .dup
  | del => exact .del
  | swap => exact .swap
  | sub => exact .sub
  | seq _ _ x y => exact .seq x y
  | call _ x => exact .call x
  | done => exact .done
  | more _ _ x y => exact .more x y

theorem total {f p s t} (a : Run f p s t) : ∃ k, Time f p s t k := by
  induction a with
  | reset => exact ⟨_,.reset⟩
  | ask => exact ⟨_,.ask⟩
  | inc => exact ⟨_,.inc⟩
  | dec => exact ⟨_,.dec⟩
  | dup => exact ⟨_,.dup⟩
  | del => exact ⟨_,.del⟩
  | swap => exact ⟨_,.swap⟩
  | sub => exact ⟨_,.sub⟩
  | done => exact ⟨_,.done⟩
  | seq _ _ x y =>
    obtain ⟨i,l⟩ := x
    obtain ⟨j,r⟩ := y
    exact ⟨_,.seq l r⟩
  | call _ x =>
    obtain ⟨i,l⟩ := x
    exact ⟨_,.call l⟩
  | more _ _ x y =>
    obtain ⟨i,l⟩ := x
    obtain ⟨j,r⟩ := y
    exact ⟨_,.more l r⟩

def seen (f : Rate) (t i : Nat) :=
  ∃ j, j ≤ t ∧ Time f (decode i) [i] [0] j

def guess (f t i) := if seen f t i then 1 else 0

def stable (f n k) :=
  ∀ p, depth p ≤ 2*n → ∀ t, k ≤ t → guess f t (code p) = bit f (code p)

def settle (f n) := minimum (stable f n)

theorem criterion {f n k} : stable f n k ↔
    ∀ p, depth p ≤ 2*n → Solves f p (code p) 0 → seen f k (code p) := by
  constructor
  · intro h p l a
    have v := h p l k (Nat.le_refl _)
    rw [guess,bit,back,ite_eq_left a] at v
    split at v
    · assumption
    · exact False.elim (Nat.zero_ne_one v)
  intro u p l t j
  rw [guess,bit,back]
  by_cases z : Solves f p (code p) 0
  · obtain ⟨i,b,g⟩ := u p l z
    have e : seen f t (code p) := ⟨i,Nat.le_trans b j,g⟩
    rw [ite_eq_left e,ite_eq_left z]
  have s : ¬ seen f t (code p) := by
    rintro ⟨i,_,b⟩
    rw [back] at b
    exact z (sound b)
  rw [ite_eq_right s,ite_eq_right z]

theorem minimumTime (f n) :
    stable f n (settle f n) ∧ ∀ k, stable f n k → settle f n ≤ k := by
  let T (p : Cmd) := Time f p [code p] [0]
  obtain ⟨b,h⟩ := Machine.boundOn (pool (2*n))
    (fun p k => minimum (T p) = k) (fun _ _ _ w l => w.symm.trans l)
  apply minimumSpec
  refine ⟨b,criterion.mpr ?_⟩
  intro p l s
  refine ⟨_,h p (covers l) _ rfl,?_⟩
  rw [back]
  exact (minimumSpec (total s)).1
open Cmd

def literal : Nat → Cmd
  | 0 => reset
  | n+1 => seq (literal n) inc

theorem literalDepth (n) : depth (literal n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [literal,depth,ih]
    omega

theorem writes (f : Rate) (n) (s : Stack) : Run f (literal n) s [n] := by
  induction n with
  | zero => exact .reset
  | succ n ih => exact .seq ih .inc

theorem finishes (f v) : Run f (loop dec) [v] [0] := by
  induction v with
  | zero => exact .done
  | succ v ih => exact .more .dec ih

theorem slow {f t v} (e : Time f (loop dec) [v] [0] t) : v < t := by
  induction v generalizing t with
  | zero =>
    cases e with | done => exact Nat.zero_lt_one
  | succ v ih =>
    cases e with
    | more g r =>
      cases g
      have s := ih r
      omega

def delay (n p) := seq (seq (literal n) p) (loop dec)

theorem strict : Summit.Lift settle := by
  intro f n h p v l s
  let q := delay n p
  have d : depth q ≤ 2*n := by
    unfold q delay
    simp only [depth,literalDepth]
    omega
  have a : Run f (seq (literal n) p) [code q] [v] := .seq (writes _ _ _) s
  have g : Solves f q (code q) 0 := .seq a (finishes _ _)
  obtain ⟨i,j,u⟩ := criterion.mp (minimumTime f n).1 q d g
  rw [back] at u
  unfold q delay at u
  cases u with
  | seq b r =>
    have x := unique (sound b) a
    rw [x] at r
    have e := slow r
    omega
end OwnCode
end
end TreeColors

/- ColorBeyondRows -/
namespace TreeColors
open Classical
noncomputable section
namespace OwnCode
open Desk Exchange Cmd

def newRow (f : Rate) (i : Nat) :=
  if i%2=0 then f (i/2) else bit f (i/2)

theorem evenRow (f x) : newRow f (x*2) = f x := by simp [newRow]

def slot : Nat → Rate
  | 0, x => x*2
  | k+1, x => slot k x*2+1

theorem uniqueSlot {k j x y} (h : slot k x = slot j y) : k=j ∧ x=y := by
  induction k generalizing j with
  | zero => cases j <;> simp only [slot] at h <;> omega
  | succ k ih =>
    cases j with
    | zero => simp only [slot] at h;omega
    | succ j =>
      rw [slot,slot] at h
      have a := ih (j:=j) (by omega)
      omega

def weave (F : Nat → Rate) (i : Nat) :=
  if w : ∃ t : Nat × Nat, slot t.1 t.2 = i then F (choose w).1 (choose w).2
  else 0

theorem readWeave (F k x) : weave F (slot k x) = F k x := by
  have w : ∃ t : Nat × Nat, slot t.1 t.2 = slot k x := ⟨(k,x),rfl⟩
  rw [weave,dite_eq_left w]
  obtain ⟨a,b⟩ := uniqueSlot (choose_spec w)
  rw [a,b]

def stages (g : Rate) (k : Nat) := repeatOp newRow k g

def all (g : Rate) := weave (stages g)
end OwnCode
end
end TreeColors

/- ColorDissent -/
namespace TreeColors
noncomputable section
namespace Levels
open Desk Exchange Summit OwnCode

def source88 : Source := fun U f => OwnCode.all (source87 U f)

theorem expands88 : expands source88 := by
  intro U w f n h
  let q := Cmd.seq (raise .inc) (.seq (raise .inc) fetch)
  let g := source88 U f
  have b (x) : g (x*2) = source87 U f x := readWeave (stages _) 0 x
  have s : Solves g q n (g (n*2*2*2)) :=
    .seq (timesTwo _ _) (.seq (timesTwo _ _) (.seq (timesTwo _ _) .ask))
  have l : directory U f (n*2) = f n := base _ _ _
  rw [b,older87,l] at s
  exact w _ h (Nat.le_trans (by decide : depth q ≤ 256) h) s

def growth87 := boost source87 mobilize

def rate87 := liftGauge fuel

theorem build87 : Builds growth87 rate87 := boostOK mobile expands87

def growth88 := boost source88 growth87

def rate88 := liftGauge rate87

def engine88 := growth88 engine87

def gauge88 := rate88 gauge87

def control88 := engine88 control87

def meter88 := gauge88 meter87

theorem build88 : Builds growth88 rate88 := boostOK build87 expands88

theorem imp88 : Improves engine88 gauge88 := build88.gives imp87

theorem sound88 : Sound control88 meter88 := imp88.preserves sound87
end Levels
namespace OwnCode

def run := Levels.control88 settle Drops.run
end OwnCode
namespace Summit
open Levels

def rank88 : Rate := fun x => meter88 one x (rank87 x)

theorem floor88 : Track rank88 OwnCode.run :=
  track (sound88.valid (basic OwnCode.strict)) floor87
end Summit
end
end TreeColors

/- ColorRelative -/
namespace TreeColors
noncomputable section
namespace Relative
open Desk OwnCode

def cap (c : Nat → Rate) := newRow (weave c)
open Levels Blueprints

def alongTree (g : Rate) : Plan → Rate
  | .bud => newRow g
  | .fan c => cap (fun i => alongTree g (c i))

def listAll (g : Rate) : Nat → Rate
  | 0 => g
  | k+1 => alongTree g (plan g (decode k))

def full (g : Rate) := cap (listAll g)

theorem four (g x) : full g (x*2*2) = g x := by
  unfold full cap
  rw [evenRow,show x*2 = slot 0 x by rfl,readWeave]
  rfl
end Relative
end
end TreeColors

/- ColorDeletion -/
namespace TreeColors
noncomputable section
namespace Deletion

abbrev Word := List Bool

def ones : Word → Nat
  | [] => 0
  | b::s => b.toNat + ones s

def sum : Word → Nat
  | [] => 0
  | b::s => sum s + ones (b::s)

inductive Put (b : Bool) : Word → Word → Prop where
  | front {s} : Put b s (b::s)
  | later {x s t} : Put b s t → Put b (x::s) (x::t)

def correct (m k : Nat) :=
  0 < k ∧ ∀ (s : Word) b c t u, s.length+1=m →
    Put b s t → Put c s u → sum t % k = sum u % k → t=u
variable {b c : Bool} {s t u : Word}

theorem count (h : Put b s t) : ones t = b.toNat + ones s := by
  induction h with
  | front => rfl
  | later _ ih => simp only [ones,ih];omega

theorem within (s : Word) : ones s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons b s ih =>
    cases b <;> simp [ones] <;> omega

theorem bounds (h : Put b s t) :
    sum s ≤ sum t ∧ sum t ≤ sum s+s.length+1 ∧
    (b=false → sum t ≤ sum s+ones s) ∧
    (b=true → sum s+ones s < sum t) := by
  induction h with
  | @front s =>
    have u := within s
    cases b <;> simp [sum,ones] <;> omega
  | @later x s t h ih =>
    have g := count h
    cases b <;> cases x <;> simp [sum,ones] at * <;> omega

theorem first (h : Put b s t) (e : sum t = sum (b::s)) : t=b::s := by
  induction h with
  | front => rfl
  | @later x s t h ih =>
    have g := count h
    have a := bounds h
    have u : x=b := by
      cases b <;> cases x <;> simp [sum,ones] at * <;> omega
    subst x
    have z : sum t = sum (b::s) := by
      simp only [sum,ones] at e ⊢
      omega
    rw [ih z]

theorem unique (h : Put b s t) (a : Put c s u) (e : sum t = sum u) : t=u := by
  have d : b=c := by
    have p := bounds h
    have q := bounds a
    cases b <;> cases c <;> simp at * <;> omega
  subst c
  induction h generalizing u with
  | front => exact (first a e.symm).symm
  | @later x s t h ih =>
    cases a with
    | front => exact first (.later h) e
    | @later _ _ w g =>
      simp only [sum,ones,count h,count g] at e
      rw [ih (Nat.add_right_cancel e) g]

theorem noWrap {x y k : Nat} (p : x ≤ y) (s : y < x+k)
    (e : x%k=y%k) : x=y := by
  apply Nat.le_antisymm p
  apply Nat.le_of_not_gt
  intro q
  have := Nat.le_of_dvd (by omega : 0 < y-x) (Clocks.cancel e)
  omega

theorem enough {m k} (p : m < k) : correct m k := by
  refine ⟨by omega,?_⟩
  intro s b c t u l h a g
  apply unique h a
  have q := bounds h
  have r := bounds a
  rcases Nat.le_total (sum t) (sum u) with i|i
  · exact noWrap i (by omega) g
  exact (noWrap i (by omega) g.symm).symm

def zeros (n : Nat) : Word := List.replicate n false

theorem black (n) :
    (zeros n).length = n ∧ ones (zeros n)=0 ∧ sum (zeros n)=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have z : zeros (n+1) = false::zeros n := List.replicate_succ
    rw [z]
    simp [ones,sum,ih.1,ih.2.1,ih.2.2]

theorem spike {n i} (p : i ≤ n) :
    ∃ t, Put true (zeros n) t ∧ sum t=i+1 := by
  induction i generalizing n with
  | zero =>
    exact ⟨_,.front,by simp [sum,ones,(black n).2.1,(black n).2.2]⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨t,u,e⟩ := ih (by omega : i ≤ n)
      have z : zeros (n+1) = false::zeros n := List.replicate_succ
      rw [z]
      exact ⟨_,.later u,by simp [sum,ones,e,count u,(black n).2.1]⟩

theorem sharp {m k} : correct m k ↔ m < k := by
  refine ⟨?_,enough⟩
  intro h
  have l := h.1
  apply Nat.lt_of_not_ge
  intro a
  obtain ⟨t,p,e⟩ := spike (by omega : k-1 ≤ m-1)
  have w : sum t=k := by omega
  have g : sum (false::zeros (m-1))=0 := by
    simp [sum,ones,(black (m-1)).2.1,(black (m-1)).2.2]
  have eq := h.2 _ true false _ _ (by rw [(black (m-1)).1];omega)
    p .front (by rw [w,g,Nat.mod_self,Nat.zero_mod])
  rw [eq,g] at w
  omega
open Desk

def supports (f n k) := ∀ m, Spectrum f n m → correct m k

def price (f n) := minimum (supports f n)

theorem optimal (f n) :
    supports f n (price f n) ∧ ∀ k, supports f n k → price f n ≤ k := by
  obtain ⟨b,q⟩ := bounded f n
  exact minimumSpec ⟨b+1,fun m h => enough (Nat.lt_succ_of_le (q m h))⟩

theorem strict : Summit.Lift price := by
  intro f n _ p v d s
  exact sharp.mp ((optimal f n).1 v ⟨p,by omega,s⟩)
end Deletion
end
end TreeColors

/- ColorBranching -/
namespace TreeColors
noncomputable section
namespace Levels
open Desk Summit Exchange

def source89 : Source := fun U f => Relative.full (source88 U f)

theorem recovers89 (U f x) : source89 U f (x*2*2*2*2*2) = f x := by
  rw [source89,Relative.four]
  have w (y) : source88 U f (y*2)=source87 U f y :=
    OwnCode.readWeave (OwnCode.stages _) 0 y
  rw [w,older87]
  exact base _ _ _

theorem expands89 : expands source89 := by
  intro U u f x h
  let d := raise Cmd.inc
  let q := Cmd.seq d (.seq d (.seq d (.seq d fetch)))
  let g := source89 U f
  have a : Solves g q x (g (x*2*2*2*2*2)) :=
    .seq (timesTwo _ _) (.seq (timesTwo _ _) (.seq (timesTwo _ _)
      (.seq (timesTwo _ _) (.seq (timesTwo _ _) .ask))))
  unfold g at a
  rw [recovers89] at a
  exact u _ h (Nat.le_trans (by decide : depth q ≤ 256) h) a

def growth89 := boost source89 growth88

def rate89 := liftGauge rate88

def engine89 := growth89 engine88

def gauge89 := rate89 gauge88

def control89 := engine89 control88

def meter89 := gauge89 meter88

theorem build89 : Builds growth89 rate89 := boostOK build88 expands89

theorem imp89 : Improves engine89 gauge89 := build89.gives imp88

theorem sound89 : Sound control89 meter89 := imp89.preserves sound88
end Levels
namespace Deletion

def run := Levels.control89 price OwnCode.run
end Deletion
namespace Summit
open Levels

def rank89 : Rate := fun x => meter89 one x (rank88 x)

theorem floor89 : Track rank89 Deletion.run :=
  track (sound89.valid (basic Deletion.strict)) floor88
end Summit
end
end TreeColors

/- ColorScripts -/
namespace TreeColors
noncomputable section
namespace Scripts
open Desk OwnCode Relative Blueprints

def meaning (H : Operator) : Cmd → Operator
  | .ask => id
  | .inc => H
  | .call p => fun g => alongTree g (plan g p)
  | .seq p q => fun g => meaning H q (meaning H p g)
  | .loop p => fun g => cap (fun k => repeatOp (meaning H p) k g)
  | _ => id

def menu (H : Operator) (g : Rate) : Nat → Rate
  | 0 => g
  | k+1 => meaning H (decode k) g

def book (H : Operator) : Operator := fun g => cap (menu H g)

theorem recovers (H g x) : book H g (x*2*2) = g x := by
  unfold book cap
  rw [evenRow,show x*2 = slot 0 x by rfl,readWeave]
  rfl
end Scripts
end
end TreeColors

/- ColorWeighing -/
namespace TreeColors
noncomputable section
namespace Scales

def values : List Nat → List Int
  | [] => [0]
  | w::l =>
    let s := values l
    (s.map (fun x : Int => x-w)) ++ s ++ (s.map (fun x : Int => x+w))

def measures (n : Nat) (l : List Nat) :=
  ∀ x : Int, -(n:Int) ≤ x → x ≤ n → x ∈ values l

def possible (n k) := ∃ l : List Nat, l.length ≤ k ∧ measures n l

def radius : Nat → Nat
  | 0 => 0
  | k+1 => 3*radius k + 1

def weights : Nat → List Nat
  | 0 => []
  | k+1 => (2*radius k + 1)::weights k

theorem len (k) : (weights k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [weights,List.length_cons,ih]

theorem outcomes (l) : (values l).length = 3^l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [values,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega

theorem necessary {n k} (p : possible n k) : 2*n+1 ≤ 3^k := by
  obtain ⟨l,m,h⟩ := p
  let g := fun i : Nat => (i:Int)-n
  let a := (List.range (2*n+1)).map g
  have nd : a.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro i j t
    change g i ≠ g j
    unfold g
    omega
  have s : a ⊆ values l := by
    intro x t
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp t
    have u := List.mem_range.mp r
    apply h <;> unfold g <;> omega
  have v := nd.length_le_of_subset s
  unfold a at v
  rw [List.length_map,List.length_range,outcomes] at v
  exact Nat.le_trans v (Nat.pow_le_pow_right (by decide) m)

theorem full (k) : measures (radius k) (weights k) := by
  induction k with
  | zero =>
    intro x l h
    simp only [radius] at l h
    rw [show x = 0 by omega]
    exact List.mem_cons_self
  | succ k ih =>
    intro x l h
    rw [radius] at l h
    rw [weights,values]
    by_cases b : (radius k:Int) < x
    · apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨x-↑(2*radius k+1:Nat),ih _ (by omega) (by omega),by omega⟩
    apply List.mem_append.mpr
    left
    by_cases r : x < -(radius k:Int)
    · apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨x+↑(2*radius k+1:Nat),ih _ (by omega) (by omega),by omega⟩
    exact List.mem_append.mpr (.inr (ih _ (by omega) (by omega)))

theorem triple (k) : 2*radius k + 1 = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [radius,Nat.pow_succ,← ih];omega

theorem sharp {n k} : possible n k ↔ 2*n+1 ≤ 3^k := by
  refine ⟨necessary,?_⟩
  intro h
  have e := triple k
  exact ⟨weights k,Nat.le_of_eq (len k),fun x a b => full k x (by omega) (by omega)⟩
open Desk Cmd

def enough (f n k) := ∀ m, Spectrum f n m → possible m k

def price (f n) := minimum (enough f n)

theorem optimal (f n) :
    enough f n (price f n) ∧ ∀ k, enough f n k → price f n ≤ k := by
  obtain ⟨b,h⟩ := bounded f n
  apply minimumSpec
  refine ⟨2*b,?_⟩
  intro m l
  have r := h m l
  exact sharp.mpr (Nat.le_trans (by omega : 2*m+1 ≤ 2*b+1) (Nat.le_trans
    (Nat.lt_two_pow_self (n:=2*b)) (Nat.pow_le_pow_left (by decide) _)))

theorem names {f n p v} (h : 256 ≤ n) (l : depth p ≤ n) (s : Solves f p n v) :
    Spectrum f n (4^v) := by
  let four := seq (raise inc) (raise inc)
  let g := fun x : Nat => x*4
  have a (x) : Solves f four x (g x) := by
    have r : Solves f four x (x*2*2) := .seq (timesTwo _ _) (timesTwo _ _)
    rw [Nat.mul_assoc] at r
    exact r
  let init := seq dup (.seq (.call (.seq reset inc)) swap)
  let finish := seq (.loop (body four)) del
  have d : depth (seq init finish) ≤ 32 := by decide
  have u : Run f init [v] [v,1] := .seq .dup (.seq (.call (.seq .reset .inc)) .swap)
  have y : Run f finish [v,1] [repeatOp g v 1] := .seq (cycling a _ _) .del
  have t (i) : repeatOp g i 1 = 4^i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [repeatOp,ih,Nat.pow_succ]
  rw [t] at y
  exact ⟨seq p (seq init finish),by change max (depth p) (depth (seq init finish))+1 ≤ 2*n;omega,
    .seq s (.seq u y)⟩

theorem strict : Summit.Lift price := by
  intro f n h p v l s
  have r := necessary ((optimal f n).1 _ (names h l s))
  apply Nat.lt_of_not_ge
  intro e
  have v' := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) e)
    (Nat.pow_le_pow_left (by decide : 3 ≤ 4) v)
  omega
end Scales
end
end TreeColors

/- ColorInterpreted -/
namespace TreeColors
noncomputable section
namespace Levels
open Desk Summit

def source90 : Source := fun U f => Scripts.book Relative.full (source89 U f)

def doubleBy : Nat → Cmd
  | 0 => .seq .dup .del
  | i+1 => .seq (doubleBy i) (raise .inc)

def twice (x : Nat) := x*2

theorem doubled (x i f) :
    Solves f (doubleBy i) x (repeatOp twice i x) := by
  induction i with
  | zero => exact .seq .dup .del
  | succ i ih => exact .seq ih (timesTwo _ _)

def Port (V : Source) (k : Nat) :=
  ∀ U f x, V U f (repeatOp twice k x) = f x

theorem Port.sufficient {V k} (j : Port V k) (s : depth (.seq (doubleBy k) .ask) ≤ 256) :
    expands V := by
  intro U u f n h
  have e : Solves (V U f) (.seq (doubleBy k) .ask) n (V U f (repeatOp twice k n)) :=
    .seq (doubled _ _ _) .ask
  rw [j] at e
  exact u _ h (Nat.le_trans s h) e

theorem port90 : Port source90 7 := by
  intro U f x
  exact (Scripts.recovers Relative.full (source89 U f) (x*2*2*2*2*2)).trans
    (recovers89 U f x)

theorem expands90 : expands source90 := Port.sufficient port90 (by decide)

def growth90 := boost source90 growth89

def rate90 := liftGauge rate89

def engine90 := growth90 engine89

def gauge90 := rate90 gauge89

def control90 := engine90 control89

def meter90 := gauge90 meter89

theorem build90 : Builds growth90 rate90 := boostOK build89 expands90

theorem imp90 : Improves engine90 gauge90 := build90.gives imp89

theorem sound90 : Sound control90 meter90 := imp90.preserves sound89
end Levels
namespace Scales

def run := Levels.control90 price Deletion.run
end Scales
namespace Summit
open Levels

def rank90 : Rate := fun x => meter90 one x (rank89 x)

theorem floor90 : Track rank90 Scales.run :=
  track (sound90.valid (basic Scales.strict)) floor89
end Summit
end
end TreeColors

/- ColorKinds -/
namespace TreeColors
noncomputable section
namespace TypesUp

def Level : Nat → Type
  | 0 => Rate
  | k+1 => Level k → Level k

def unite : (k : Nat) → (Nat → Level k) → Level k
  | 0 => Relative.cap
  | k+1 => fun a x => unite k (fun i => a i x)

def rise (k) : Level (k+2) :=
  fun (F : Level (k+1)) (x : Level k) => unite k (fun i => repeatOp F i x)

def seed : (k : Nat) → Level (k+2)
  | 0 => Scripts.book
  | k+1 => rise (k+1)

def lower : (k : Nat) → Level (k+2) → Operator
  | 0 => fun H => H Relative.full
  | k+1 => fun H => lower k (H (seed k))

def stage (k : Nat) := lower k (seed k)
end TypesUp
end
end TreeColors

/- ColorCollect -/
namespace TreeColors
noncomputable section
namespace Levels
open Relative Summit Desk

/-- Slot zero keeps the input oracle available at a fixed small address. -/
def gather (V : Source) (F : Nat → Operator) : Source :=
  fun U f => cap (fun
    | 0 => f
    | k+1 => F k (V U f))

theorem gatherPort (V F) : Port (gather V F) 2 := by
  intro U f x
  change cap _ (x*2*2) = f x
  unfold cap
  rw [OwnCode.evenRow,show x*2=OwnCode.slot 0 x by rfl,OwnCode.readWeave]

theorem growsGather (V F) : expands (gather V F) :=
  Port.sufficient (gatherPort V F) (by decide)

def source91 := gather source90 TypesUp.stage

theorem expands91 : expands source91 := growsGather _ _
end Levels
end
end TreeColors

/- ColorParcels -/
namespace TreeColors
noncomputable section
namespace Parcels

abbrev Bag := List Nat

def fair (d : Nat) (l : Bag) := l.length = d ∧ d ∣ l.sum

def picks (d : Nat) (l : Bag) :=
  ∃ a r, l.Perm (a ++ r) ∧ fair d a

def guarantees (d k : Nat) := ∀ l : Bag, k ≤ l.length → picks d l

theorem pairable {d a b c} (x : fair d a) (y : fair d b) (z : fair d c) :
    fair (d*2) (a++b) ∨ fair (d*2) (a++c) ∨ fair (d*2) (b++c) := by
  obtain ⟨la,i,e⟩ := x
  obtain ⟨lb,j,f⟩ := y
  obtain ⟨lc,k,g⟩ := z
  have add {u v : Bag} {m n} (s : u.length=d) (t : v.length=d)
      (h : u.sum=d*m) (l : v.sum=d*n) (q : 2 ∣ m+n) : fair (d*2) (u++v) := by
    refine ⟨by rw [List.length_append,s,t];omega,?_⟩
    rw [List.sum_append,h,l,← Nat.mul_add]
    exact Nat.mul_dvd_mul_left d q
  have w : 2 ∣ i+j ∨ 2 ∣ i+k ∨ 2 ∣ j+k := by omega
  rcases w with h|h|h
  · exact .inl (add la lb e f h)
  · exact .inr (.inl (add la lc e g h))
  exact .inr (.inr (add lb lc f g h))

theorem choosePair {l : List Bag} {d} (m : 3 ≤ l.length) (e : ∀ a ∈ l, fair d a) :
    ∃ a b r, l.Perm (a::b::r) ∧ fair (d*2) (a++b) := by
  match l with
  | a::b::c::r =>
    rcases pairable (e a (by simp)) (e b (by simp)) (e c (by simp)) with h|h|h
    · exact ⟨a,b,c::r,.refl _,h⟩
    · exact ⟨a,c,b::r,.cons a (.swap ..),h⟩
    exact ⟨b,c,a::r,(List.Perm.swap b a _).trans (.cons b (.swap ..)),h⟩
  | [] | [_] | [_,_] => simp at m

theorem layer {l : List Bag} {d} (e : ∀ a ∈ l, fair d a) (k : Nat)
    (v : 2*k+1 ≤ l.length) :
    ∃ (s : List Bag) (r : Bag), s.length=k ∧ (∀ a ∈ s, fair (d*2) a) ∧
      l.flatten.Perm (s.flatten ++ r) := by
  induction k generalizing l with
  | zero => exact ⟨[],l.flatten,rfl,by simp,.refl _⟩
  | succ k ih =>
    obtain ⟨a,b,t,p,z⟩ := choosePair (by omega) e
    have le := p.length_eq
    simp only [List.length_cons] at le
    obtain ⟨s,r,m,h,g⟩ := ih (l:=t)
      (fun c q => e c (p.mem_iff.mpr (by simp [q]))) (by omega)
    refine ⟨(a++b)::s,r,by rw [List.length_cons,m],?_,p.flatten.trans ?_⟩
    · intro x w
      rcases List.mem_cons.mp w with rfl|j
      · exact z
      exact h x j
    simp only [List.flatten_cons,List.append_assoc]
    exact (g.append_left b).append_left a

theorem combine (k : Nat) {l : List Bag} {d} (e : ∀ a ∈ l, fair d a)
    (v : 2*2^k ≤ l.length+1) : picks (d*2^k) l.flatten := by
  induction k generalizing d l with
  | zero =>
    cases l with
    | nil => simp at v
    | cons x w => exact ⟨x,w.flatten,.refl _,by simpa using e x List.mem_cons_self⟩
  | succ k ih =>
    have t : 0 < 2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at v ⊢
    obtain ⟨s,r,h,q,p⟩ := layer e (2*2^k-1) (by omega)
    obtain ⟨a,u,z,y⟩ := ih q (by omega)
    refine ⟨a,u++r,p.trans ?_,?_⟩
    · rw [← List.append_assoc]
      exact z.append_right r
    rw [Nat.mul_comm (2^k),← Nat.mul_assoc]
    exact y

theorem all (k) (l : Bag) (v : 2*2^k ≤ l.length+1) : picks (2^k) l := by
  let s := l.map (fun a => [a])
  have w : ∀ a ∈ s, fair 1 a := by
    intro a g
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp g
    exact ⟨rfl,Nat.one_dvd _⟩
  have j : s.flatten=l := by
    unfold s
    clear v w
    induction l <;> simp_all only [List.map_nil,List.map_cons,List.flatten_nil,
      List.flatten_cons,List.singleton_append]
  have u := combine k w (by unfold s;rw [List.length_map];exact v)
  rwa [Nat.one_mul,j] at u

def trap (d : Nat) : Bag := List.replicate (d-1) 0 ++ List.replicate (d-1) 1

theorem counts {l : Bag} (w : ∀ x ∈ l, x = 0 ∨ x = 1) :
    l.sum = l.count 1 ∧ l.length = l.count 0+l.count 1 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih =>
    have e := ih (fun t p => w t (List.mem_cons_of_mem _ p))
    rcases w x List.mem_cons_self with rfl|rfl <;>
      simp <;> omega

theorem fails {d} (h : 0 < d) : ¬picks d (trap d) := by
  rintro ⟨a,b,p,j,t⟩
  have u : ∀ x ∈ a, x = 0 ∨ x = 1 := by
    intro x q
    have e := p.mem_iff.mpr (List.mem_append.mpr (.inl q))
    simp only [trap,List.mem_append,List.mem_replicate] at e
    exact e.elim (fun z => .inl z.2) (fun z => .inr z.2)
  have x := p.count_eq 0
  have y := p.count_eq 1
  simp [trap,List.count_append,List.count_replicate] at x y
  have m := counts u
  have s : 0 < a.sum := by omega
  have z := Nat.le_of_dvd s t
  omega

theorem sharp (k b) : guarantees (2^k) b ↔ 2*2^k ≤ b+1 := by
  constructor
  · intro e
    have l := Nat.pow_pos (by decide : 0 < 2) (n:=k)
    apply Nat.le_of_not_gt
    intro g
    exact fails l (e (trap (2^k)) (by simp [trap];omega))
  intro e l h
  exact all k l (by omega)
open Desk

def enough (f n b) := ∀ k, Spectrum f n k → guarantees (2^k) b

def price (f n) := minimum (enough f n)

theorem optimal (f n) : enough f n (price f n) ∧ ∀ b, enough f n b → price f n ≤ b := by
  obtain ⟨b,h⟩ := bounded f n
  apply minimumSpec
  refine ⟨2*2^b,?_⟩
  intro k g
  have m := Nat.pow_le_pow_right (by decide : 0 < 2) (h k g)
  exact (sharp k _).mpr (by omega)

theorem strict : Summit.Lift price := by
  intro f n _ p v l a
  have z := (sharp v _).mp ((optimal f n).1 v ⟨p,by omega,a⟩)
  have m := Nat.lt_two_pow_self (n:=v)
  omega
end Parcels
end
end TreeColors

/- ColorAllKinds -/
namespace TreeColors
noncomputable section
namespace Levels
open Desk Summit

def growth91 := boost source91 growth90

def rate91 := liftGauge rate90

def engine91 := growth91 engine90

def gauge91 := rate91 gauge90

def control91 := engine91 control90

def meter91 := gauge91 meter90

theorem build91 : Builds growth91 rate91 := boostOK build90 expands91

theorem imp91 : Improves engine91 gauge91 := build91.gives imp90

theorem sound91 : Sound control91 meter91 := imp91.preserves sound90
end Levels
namespace Parcels

def run := Levels.control91 price Scales.run
end Parcels
namespace Summit
open Levels

def rank91 : Rate := fun x => meter91 one x (rank90 x)

theorem floor91 : Track rank91 Parcels.run :=
  track (sound91.valid (basic Parcels.strict)) floor90
end Summit
end
end TreeColors
