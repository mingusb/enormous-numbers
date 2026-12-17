import ColorAxes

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
