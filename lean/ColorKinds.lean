import ColorInterpreted

/-! One strict comparison across every finite type level. A transformation
is compared to another by feeding each the same argument. -/
namespace TreeColors
noncomputable section
namespace TypesUp

def Level : Nat → Type
  | 0 => Rate
  | k+1 => Level k → Level k

def stronger : (k : Nat) → Level k → Level k → Prop
  | 0 => Relative.Strict
  | k+1 => fun a b => ∀ x : Level k, stronger k (a x) (b x)

def unite : (k : Nat) → (Nat → Level k) → Level k
  | 0 => Relative.cap
  | k+1 => fun a x => unite k (fun i => a i x)

theorem beats (k) (a : Nat → Level k) (i) :
    stronger k (a i) (unite k a) := by
  induction k with
  | zero => exact Relative.upper a i
  | succ k ih => exact fun x => ih (fun j => a j x)

def rise (k) : Level (k+2) :=
  fun (F : Level (k+1)) (x : Level k) => unite k (fun i => repeatOp F i x)

theorem upgrade (k) (F : Level (k+1)) (i) :
    stronger (k+1) (fun x => repeatOp F i x) (rise k F) :=
  fun x => beats k (fun j => repeatOp F j x) i

def seed : (k : Nat) → Level (k+2)
  | 0 => Scripts.book
  | k+1 => rise (k+1)

def lower : (k : Nat) → Level (k+2) → Operator
  | 0 => fun H => H Relative.full
  | k+1 => fun H => lower k (H (seed k))

theorem lowered (k) {a b : Level (k+2)} (e : stronger (k+2) a b) (g) :
    Relative.Strict (lower k a g) (lower k b g) := by
  induction k with
  | zero => exact e Relative.full g
  | succ k ih => exact ih (e (seed k))

def stage (k : Nat) := lower k (seed k)

theorem increasing (k g) : Relative.Strict (stage k g) (stage (k+1) g) :=
  lowered k (a:=seed k) (b:=rise (k+1) (seed k)) (upgrade (k+1) (seed k) 1) g

theorem ordered {i j} (h : i < j) (g) :
    Relative.Strict (stage i g) (stage j g) := by
  induction h with
  | refl => exact increasing _ _
  | @step k _ ih => exact ih.trans (increasing k g)

theorem higherIterations (k n g) :
    Relative.Strict (lower k (fun y => repeatOp (seed k) n y) g) (stage (k+1) g) :=
  lowered k (upgrade (k+1) (seed k) n) g

end TypesUp

end
end TreeColors
