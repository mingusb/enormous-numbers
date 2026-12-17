import ColorNormalize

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
