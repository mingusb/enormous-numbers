import ColorDissent

/-! Comparing oracle power requires a compiler, since a program may
perform more oracle calls inside a loop or an isolated subroutine. -/
namespace TreeColors
noncomputable section
namespace Relative
open Desk OwnCode

def compile (r : Cmd) : Cmd → Cmd
  | .ask => .call r
  | .seq a b => .seq (compile r a) (compile r b)
  | .loop a => .loop (compile r a)
  | .call a => .call (compile r a)
  | p => p

theorem simulated {f g r} (a : uniform g r f) {p x y} (s : Run f p x y) :
    Run g (compile r p) x y := by
  induction s with
  | reset => exact .reset
  | ask => exact .call (a _)
  | inc => exact .inc
  | dec => exact .dec
  | dup => exact .dup
  | del => exact .del
  | swap => exact .swap
  | sub => exact .sub
  | seq _ _ u v => exact .seq u v
  | call _ u => exact .call u
  | done => exact .done
  | more _ _ u v => exact .more u v

theorem overhead (r p) : depth (compile r p) ≤ depth p + depth r := by
  induction p <;> simp only [compile,depth] <;> omega

def Below (f g : Rate) := ∃ p, uniform g p f
def Strict (f g : Rate) := Below f g ∧ ¬ Below g f

theorem identity (f) : Below f f := ⟨.ask,fun _ => .ask⟩
theorem Below.trans {f g h} (a : Below f g) (b : Below g h) : Below f h := by
  obtain ⟨p,w⟩ := a
  obtain ⟨q,u⟩ := b
  exact ⟨compile q p,fun x => simulated u (w x)⟩

theorem Strict.left {f g h} (a : Below f g) (b : Strict g h) : Strict f h :=
  ⟨a.trans b.1,fun q => b.2 (q.trans a)⟩

theorem Strict.right {f g h} (a : Strict f g) (b : Below g h) : Strict f h :=
  ⟨a.1.trans b,fun q => a.2 (b.trans q)⟩

theorem Strict.trans {f g h} (a : Strict f g) (b : Strict g h) : Strict f h :=
  Strict.left a.1 b

theorem diagonalRise (g) : Strict g (newRow g) := by
  refine ⟨⟨Exchange.fetch,?_⟩,?_⟩
  · intro x
    have e : Solves (newRow g) Exchange.fetch x (newRow g (x*2)) := .seq (timesTwo _ _) .ask
    rwa [evenRow] at e
  rintro ⟨p,e⟩
  exact newRowStrict _ _ e

theorem read (c : Nat → Rate) (i) : Below (c i) (weave c) := by
  refine ⟨.seq (pin i) .ask,?_⟩
  intro x
  have e : Solves (weave c) (.seq (pin i) .ask) x (weave c (slot i x)) :=
    .seq (locate _ _ _) .ask
  rwa [readWeave] at e

def cap (c : Nat → Rate) := newRow (weave c)

theorem upper (c i) : Strict (c i) (cap c) :=
  Strict.left (read c i) (diagonalRise _)

open Levels Blueprints

def alongTree (g : Rate) : Plan → Rate
  | .bud => newRow g
  | .fan c => cap (fun i => alongTree g (c i))

theorem branch (g c i) :
    Strict (alongTree g (c i)) (alongTree g (.fan c)) := by
  exact upper (fun j => alongTree g (c j)) i

theorem every (g t) : Strict g (alongTree g t) := by
  induction t with
  | bud => exact diagonalRise _
  | fan c ih => exact (ih 0).trans (branch g c 0)

def listAll (g : Rate) : Nat → Rate
  | 0 => g
  | k+1 => alongTree g (plan g (decode k))

def full (g : Rate) := cap (listAll g)

theorem allPresented {g p t} (h : Writes g p [] t) :
    Strict (alongTree g t) (full g) := by
  have a := upper (listAll g) (Exchange.code p+1)
  rw [listAll,back,reads h] at a
  exact a

theorem baseStrict (g) : Strict g (full g) := upper (listAll g) 0

theorem four (g x) : full g (x*2*2) = g x := by
  unfold full cap
  rw [evenRow,show x*2 = slot 0 x by rfl,readWeave]
  rfl

theorem eventual {g f t} (e : Escapes g f) (u : Below t f) (p : Cmd) :
    ∃ b, ∀ n, b ≤ n → ¬Solves t p n (g n) := by
  obtain ⟨r,w⟩ := u
  refine ⟨256+depth p+depth r,?_⟩
  intro n h s
  exact excludes e (compile r p) (by omega) (Nat.le_trans (overhead r p) (by omega)) (simulated w s)

end Relative

end
end TreeColors
