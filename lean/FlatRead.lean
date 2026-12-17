import FlatWorld

namespace FlatTables
open Classical Census Harmonics
noncomputable section

def pull (q : Field) : Column := fun M z l => q M z (line l)

def restore (q : Column) : Field := fun M z t => ∃ l, line l = t ∧ q M z l

theorem restores (q) : pull (restore q) = q := by
  funext M z l
  apply propext
  constructor
  · rintro ⟨t,h,e⟩
    rwa [← lineInj h]
  exact fun g => ⟨_,rfl,g⟩

def single (g : Type 2 → Tape → Letter → Prop) : Field :=
  fun M z l => ∃ a r, l = a :: r ∧ g M z a

def double (g : Letter → Letter → Prop) : Field :=
  fun _ _ l => ∃ a b r, l = a :: b :: r ∧ g a b

def triple (g : Letter → Letter → Letter → Prop) : Field :=
  fun _ _ l => ∃ a b c r, l = a :: b :: c :: r ∧ g a b c

theorem one {g} {q : Column}
    (h : ∀ M z, ¬ q M z []) (e : ∀ M z x r, g M z (letter x) ↔ q M z (x::r)) :
    pull (single g) = q := by
  funext M z l
  apply propext
  cases l with
  | nil => simp [pull,single,line,h]
  | cons x t =>
    change (∃ a r, letter x::line t = a::r ∧ g M z a) ↔ q M z (x::t)
    simp only [List.cons.injEq]
    constructor
    · rintro ⟨a,r,⟨u,_⟩,v⟩
      exact (e M z x t).mp (u.symm ▸ v)
    exact fun w => ⟨_,_,⟨rfl,rfl⟩,(e _ _ _ _).mpr w⟩

theorem two {g} {q : ∀ M, Coord M → Coord M → Prop}
    (e : ∀ M x y, g (letter x) (letter y) ↔ q M x y) : pull (double g) = relation q := by
  funext M z l
  apply propext
  cases l with
  | nil => simp [pull,double,line,relation]
  | cons x t => cases t with
    | nil => simp [pull,double,line,relation]
    | cons y t =>
      simp only [pull,double,line,relation,List.map_cons,List.cons.injEq,and_assoc,exists_and_left,exists_eq_left',e]

theorem three {g} {q : ∀ M, Coord M → Coord M → Coord M → Prop}
    (e : ∀ M x y z, g (letter x) (letter y) (letter z) ↔ q M x y z) : pull (triple g) = ternary q := by
  funext M w l
  apply propext
  cases l with
  | nil => simp [pull,triple,line,ternary]
  | cons x t => cases t with
    | nil => simp [pull,triple,line,ternary]
    | cons y t => cases t with
      | nil => simp [pull,triple,line,ternary]
      | cons z t => simp only [pull,triple,line,ternary,List.map_cons,List.cons.injEq,and_assoc,exists_and_left,exists_eq_left',e]

theorem tagOne {M : Type 2} (x : Coord M) (a : Axis) :
    (letter x).1 = tag a ↔ ∃ u, x = (⟨a,u⟩ : Coord M) := by
  cases x with
  | mk b y =>
    constructor
    · intro g
      obtain rfl : b = a := tagInj g
      exact ⟨_,rfl⟩
    rintro ⟨_,e⟩
    exact congrArg (fun v : Coord M => tag v.1) e

theorem same {M} {x y : Coord M} : letter x = letter y ↔ x = y :=
  ⟨letterInj,congrArg letter⟩

end
end FlatTables
