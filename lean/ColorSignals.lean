import ColorSubcube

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
