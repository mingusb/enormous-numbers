import ColorDrops

/-! Iterate numerical output tables along countably branching plans.
Zero means no singleton output. The result v is stored as v+1. -/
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

def label : Nat → Cmd
  | 0 => .ask
  | i+1 => .call (label i)

theorem index (i) : depth (label i)-1=i := by
  have r (k) : depth (label k)=k+1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [label,depth,ih]
  rw [r]
  omega

def archive (g : Rate) : Plan → Rate
  | .bud => table g
  | .fan c => table (hub g (fun p => archive g (c (depth p-1))))

def shelf (g : Rate) (c : Nat → Plan) :=
  hub g (fun p => archive g (c (depth p-1)))

theorem branchQuery (g c i x) :
    shelf g c (address (label i) x) = archive g (c i) x := by
  unfold shelf
  rw [lookup,index]

theorem recorded {g c p x v} :
    archive g (.fan c) (address p x) = v+1 ↔ Solves (shelf g c) p x v := by
  rw [archive]
  exact returned

def catalogue (G : Library) : Library :=
  fun U f p =>
    let g := calls G U f
    archive g (plan g p)

theorem allTrees {G U f d t} (e : Writes (calls G U f) d [] t) (x) :
    calls (catalogue G) U f (address d x) = archive (calls G U f) t x := by
  unfold calls
  rw [lookup]
  unfold catalogue
  rw [reads e];rfl

end Archives

end
end TreeColors
