import CaucusFields

/-! An initial ballot can request many fields of a single witness
at once. A later ballot carries a conflict graph. Its yes votes at
each completion of the open roles must themselves be a full committee. -/
namespace Caucus
open Classical
noncomputable section

def dictionary : Nat → List Field
  | 0 => fields
  | n+1 =>
    let l := dictionary n
    fields ++ l.flatMap fun a => l.map fun b z => bond (a z) (b z)

def requests := roles.flatMap fun j => (dictionary roles.length).map fun f => (j,f)

def filed (w : List (Role × Field)) (s : Profile) :=
  ∃ z, ∀ a ∈ w, s a.1 = a.2 z

def district (u : List Role) (s t : Profile) :=
  ∀ j, j ∉ u → s j = t j

def session (v : Roster) (r : Conflict) (u : List Role) (a : Nat → Vote)
    (s : Profile) :=
  ∀ t, district u s t → full r v (fun i => a i t)

def ballot : Nat → Vote → Prop
  | 0, p => ∃ w, (∀ x ∈ w, x ∈ requests) ∧ p = filed w
  | k+1, p =>
    ∃ v r u a, graph r ∧ (∀ i ∈ v, ballot k (a i)) ∧ p = session v r u a

/-- One round for each simple conflict graph on the fields. -/
def rounds := 2^(fields.length * (fields.length-1) / 2)
def delegate (n : Nat) : Profile := fun _ => mark n
def electorate (p : Vote) (l : Roster) :=
  l.Nodup ∧ ∀ i, i ∈ l ↔ p (delegate i)
def size (k : Nat) := ∃ p l, ballot rounds p ∧ electorate p l ∧ l.length = k

def population :=
  if h : ∃ m, size m ∧ ∀ k, size k → k ≤ m then choose h else 0

def total := maximum (3*population)

end
end Caucus
