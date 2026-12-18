import DovetailVictory

namespace Dovetail

/-! Replace a finite transition table by an arbitrary triple of functions.
Only the restrictions to the first q states matter. A destination outside
the table codes a halt. Every legal table has such a presentation. -/
abbrev Next := Nat → Bool → Nat
abbrev Mask := Nat → Bool → Bool
abbrev Query := Nat → List Bool → List Bool → Prop

def actionAt (q : Nat) (d : Next) (x y : Mask) (s : Nat) (b : Bool) : Action :=
  if d s b < q then .go (x s b) (y s b) (d s b) else .halt

def table (q : Nat) (d : Next) (x y : Mask) : Machine :=
  (List.range q).map fun s => (actionAt q d x y s false,actionAt q d x y s true)

theorem tableSize (q d x y) : (table q d x y).length = q := by
  rw [table,List.length_map,List.length_range]

theorem safeAction (q d x y s b) : (actionAt q d x y s b).legal q := by
  unfold actionAt
  split
  next h => exact h
  exact True.intro

theorem tableValid (q d x y i) : Job.valid ⟨table q d x y,i⟩ := by
  intro r h
  change r ∈ table q d x y at h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  dsimp only
  rw [tableSize]
  exact ⟨safeAction _ _ _ _ _ _,safeAction _ _ _ _ _ _⟩

def actionOf (m : Machine) (i : Nat) (b : Bool) : Action :=
  match m[i]? with
  | none => .halt
  | some (x,y) => if b then y else x

def target (q : Nat) : Action → Nat
  | .halt => q
  | .go _ _ t => t

def paint : Action → Bool
  | .halt => false
  | .go b _ _ => b

def motion : Action → Bool
  | .halt => false
  | .go _ r _ => r

theorem reassemble {a : Action} {q} (h : a.legal q) :
    (if target q a < q then Action.go (paint a) (motion a) (target q a)
     else Action.halt) = a := by
  cases a with
  | halt => simp [target]
  | go b r t =>
    rw [target,ite_eq_left (show t < q from h)]
    rfl

theorem completeTable {p : Job} (a : p.valid) :
    ∃ (d : Next) (x y : Mask), table p.code.length d x y = p.code := by
  refine ⟨fun i b => target p.code.length (actionOf p.code i b),
    fun i b => paint (actionOf p.code i b),fun i b => motion (actionOf p.code i b),?_⟩
  apply List.ext_getElem (tableSize _ _ _ _)
  intro i _ h
  have e := a _ (List.getElem_mem h)
  simp only [table,List.getElem_map,List.getElem_range]
  simp only [actionAt,actionOf,List.getElem?_eq_getElem h,Bool.false_eq_true,
    ite_false,ite_true,reassemble e.1,reassemble e.2]

theorem decodeAction (q d x y s l r) :
    instruction (table q d x y) ⟨s,l,r⟩ =
    if s < q then actionAt q d x y s (r.headD false) else .halt := by
  unfold instruction
  dsimp only
  by_cases e : s < q
  · rw [ite_eq_left e]
    have hs : s < (table q d x y).length := (tableSize q d x y).symm ▸ e
    rw [List.getElem?_eq_getElem hs]
    simp only [table,List.getElem_map,List.getElem_range]
    cases r.headD false <;> rfl
  · rw [ite_eq_right e,List.getElem?_eq_none (by rw [tableSize];omega)]

end Dovetail
