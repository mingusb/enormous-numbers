import FusionReflection

/-! A column eliminates the need for a fixed ceiling on type levels.
Each operation acts on all fields. Its field at d agrees with the
original operation even when the branch tree depends on d. -/

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
/-- Apply adjacent fields, simultaneously at all levels. -/
def slide (a b : Tower) : Tower := ⟨fun d => a.val (d+1) (b.val d)⟩

theorem slides (a b v : Tower) : (∀ d, acts useTier d a b v) ↔ v = slide a b :=
  ⟨fun h => columnEq.mpr (fun i => (h i).symm),fun h i => (columnEq.mp h i).symm⟩

def seeded (t : Tree) : Tower := ⟨fun | 0 => t | _+1 => id⟩
def root (x : Tower) : Tree := x.val 0

theorem seededRule (t : Tree) (v : Tower) :
    (root v = t ∧ ∀ d x, acts useTier d v x x) ↔ v = seeded t := by
  constructor
  · rintro ⟨a,b⟩
    apply columnEq.mpr
    intro i
    cases i with
    | zero => exact a
    | succ d =>
      funext x
      obtain ⟨c,rfl⟩ := anyCell v d x
      exact b d c
  rintro rfl
  exact ⟨rfl,fun _ _ => rfl⟩

theorem seed_idle (d) : (seeded Tree.tip).val d = idle d := by cases d <;> rfl

def spread (f : Nat → Tower) : Tower :=
  ⟨fun d => fan d (fun i => (f i).val d)⟩

def spreads (g : (Nat → Tower) → Tower) :=
  ∀ f, root (g f) = Tree.fork (fun i => root (f i)) ∧
    ∀ x, slide (g f) x = g (fun i => slide (f i) x)

theorem spreadRule (g : (Nat → Tower) → Tower) :
    spreads g ↔ g = spread := by
  constructor
  · intro h
    funext f
    apply columnEq.mpr
    intro d
    induction d generalizing f with
    | zero => exact (h f).1
    | succ d ih =>
      funext x
      obtain ⟨v,rfl⟩ := anyCell (g f) d x
      exact (columnEq.mp ((h f).2 v) d).trans (ih (fun i => slide (f i) v))
  rintro rfl
  exact fun _ => ⟨rfl,fun _ => rfl⟩

/-- Evaluate each component through smaller levels. -/
def down (x : Tower) : Nat → Tower → Tree
  | 0, v => root v
  | k+1, v => down x k (slide v x)

theorem readGauge (d : Nat) (v : Tower) :
    down (seeded .tip) d v = gauge d (v.val d) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [down,ih]
    change gauge d (v.val (d+1) ((seeded .tip).val d)) = _
    rw [seed_idle]
    rfl

def voyage (f x : Tower) : Tree → Tower :=
  fold (slide f x) (fun r => slide f (spread (ahead x r)))

theorem voyageAt (f x : Tower) (t : Tree) (d : Nat) :
    (voyage f x t).val d = march d (f.val (d+1)) (x.val d) t := by
  induction t with
  | tip => rfl
  | fork t ih =>
    change f.val (d+1) (fan d (fun i => (ahead x (fun j => voyage f x (t j)) i).val d)) =
      f.val (d+1) (fan d (ahead (x.val d)
        (fun j => march d (f.val (d+1)) (x.val d) (t j))))
    apply congrArg (f.val (d+1))
    apply congrArg (fan d)
    funext i
    cases i with
    | zero => rfl
    | succ j => exact ih j

def successive (d : Nat) (f x : Tower) : Nat → Tower
  | 0 => slide f x
  | i+1 =>
    let y := successive d f x i
    voyage f y (down (seeded .tip) d y)

theorem successiveAt (d : Nat) (f x : Tower) (i : Nat) :
    (successive d f x i).val d = orbit d (f.val (d+1)) (x.val d) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [successive,voyageAt,readGauge,ih,orbit]

end
end Fusion.Bridge
