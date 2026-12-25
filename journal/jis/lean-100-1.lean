def session (v : Roster) (r : Conflict) (u : List Role) (a : Nat → Vote)
    (s : Profile) :=
  ∀ t, district u s t → full r v (fun i => a i t)
def ballot : Nat → Vote → Prop
  | 0, p => ∃ w, (∀ x ∈ w, x ∈ requests) ∧ p = filed w
  | k+1, p =>
    ∃ v r u a, graph r ∧ (∀ i ∈ v, ballot k (a i)) ∧ p = session v r u a
def rounds := 2^(fields.length * (fields.length-1) / 2)
def electorate (p : Vote) (l : Roster) :=
  l.Nodup ∧ ∀ i, i ∈ l ↔ p (delegate i)
def size (k : Nat) := ∃ p l, ballot rounds p ∧ electorate p l ∧ l.length = k
def population :=
  if h : ∃ m, size m ∧ ∀ k, size k → k ≤ m then choose h else 0
def total := maximum (3*population)

noncomputable def hundredthEntry := Caucus.total
