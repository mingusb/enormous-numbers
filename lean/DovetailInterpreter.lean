import DovetailTables

namespace Dovetail

/-! An equivalent finite-fuel interpreter, represented in the allocation
language below. It tests exactly the same runs as the round scheduler. -/
def walk (m : Machine) : Nat → Option Head → Option Head
  | 0, h => h
  | t+1, h => walk m t (step m h)

theorem blankWalk (m t) : walk m t none = none := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem walkStep (m t h) : walk m t (step m h) = step m (walk m t h) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => exact ih (step m h)

theorem walkStart (p t) : walk p.code t (start p) = run p t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,walkStep,ih,run]

open Classical
noncomputable section

def propagation (q : Nat) (d : Next) (x y : Mask) (f : Query)
    (s : Nat) (l r : List Bool) : Prop :=
  let b := r.headD false
  let a := d s b
  Code.branch (s < q)
    (Code.branch (a < q)
      (Code.branch (y s b = true)
        (f a (x s b :: l) r.tail)
        (f a l.tail (l.headD false :: x s b :: r.tail))) True) True

def look (q : Nat) (d : Next) (x y : Mask) :=
  Code.loop (fun (_ : Nat) (_ _ : List Bool) => False)
    (fun _ => propagation q d x y)

theorem lookWalk (q d x y t s l r) :
    look q d x y t s l r ↔ walk (table q d x y) t (some ⟨s,l,r⟩) = none := by
  unfold look
  induction t generalizing s l r with
  | zero => simp [Code.loop,walk]
  | succ t ih =>
    rw [Code.loop,walk,step,decodeAction]
    by_cases g : s < q
    · by_cases h : d s (r.headD false) < q
      · cases v : y s (r.headD false) <;>
          simp only [actionAt,propagation,Code.branch,ite_eq_left g,ite_eq_left h,v,ih] <;> simp
      · simp only [actionAt,propagation,Code.branch,ite_eq_left g,ite_eq_right h,blankWalk] <;> simp
    · simp [propagation,Code.branch,g,blankWalk]

def observedBy (q d x y i t) := look q d x y t 0 [] i

theorem observedRun (q d x y i t) :
    observedBy q d x y i t ↔ run ⟨table q d x y,i⟩ t = none := by
  rw [observedBy,lookWalk,← walkStart]
  rfl

end

end Dovetail
