import KineticThreshold

/-! A list representation of products of cyclic groups, used in the comparison only. -/
namespace TreeColors.ListGroup
open Classical Abelian
noncomputable section
abbrev Vector := List Nat

inductive Valid : Shape → Vector → Prop
  | unit : Valid [] []
  | put {a x s u} : x < 2^a → Valid s u → Valid (a::s) (x::u)

def join : Shape → Vector → Vector → Vector
  | a::s, x::u, y::v => (x+y)%2^a :: join s u v
  | _, _, _ => []

def Fits (s t : Shape) :=
  ∃ f : Vector → Vector,
    f (List.replicate s.length 0) = List.replicate t.length 0 ∧
    (∀ x, Valid s x → Valid t (f x)) ∧
    (∀ x y, Valid s x → Valid s y → f (join s x y) = join t (f x) (f y)) ∧
    ∀ x y, Valid s x → Valid s y → f x = f y → x = y

def write : (s : Shape) → space s → Vector
  | [], _ => []
  | _::s, (x,u) => x.val :: write s u

theorem injective (s) {x y : space s} (e : write s x = write s y) : x = y := by
  induction s with
  | nil => cases x; cases y; rfl
  | cons a s ih =>
    rcases x with ⟨x,u⟩
    rcases y with ⟨y,v⟩
    have h := List.cons.inj e
    exact Prod.ext (Fin.ext h.1) (ih h.2)

theorem valid (s) (x : space s) : Valid s (write s x) := by
  induction s with
  | nil => exact .unit
  | cons a s ih =>
    rcases x with ⟨x,u⟩
    exact .put x.isLt (ih u)

theorem onto {s x} (h : Valid s x) : ∃ y, write s y = x := by
  induction h with
  | unit => exact ⟨(),rfl⟩
  | put h _ ih =>
    obtain ⟨y,rfl⟩ := ih
    exact ⟨(⟨_,h⟩,y),rfl⟩

theorem zero (s) : write s (origin s) = List.replicate s.length 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.length_cons,List.replicate_succ,← ih]
    rfl

theorem addMap (s) (x y : space s) :
    write s (Abelian.add s x y) = join s (write s x) (write s y) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases x with ⟨x,u⟩
    rcases y with ⟨y,v⟩
    rw [Abelian.add,write,write,write,join,ih]
    rfl

def restore (s : Shape) (x : Vector) : space s :=
  if h : Valid s x then choose (onto h) else origin s

theorem restored {s x} (h : Valid s x) : write s (restore s x) = x := by
  unfold restore
  rw [dite_eq_left h]
  exact choose_spec (onto h)

theorem recover (s) (u : space s) : restore s (write s u) = u :=
  injective s (restored (valid s u))

theorem equivalent (s t : Shape) : Fits s t ↔ Abelian.Fits s t := by
  constructor
  · rintro ⟨f,o,c,p,a⟩
    let g (x : space s) := restore t (f (write s x))
    have e (x) : write t (g x) = f (write s x) := restored (c _ (valid s x))
    refine ⟨g,injective t ?_,fun x y => injective t ?_,fun x y h => injective s ?_⟩
    · rw [e,zero,zero,o]
    · rw [e,addMap,addMap,e,e,p _ _ (valid s x) (valid s y)]
    · exact a _ _ (valid s x) (valid s y) (by rw [← e,← e,h])
  rintro ⟨f,o,p,a⟩
  let g := fun x => write t (f (restore s x))
  have e (x) : g (write s x) = write t (f x) := by unfold g;rw [recover]
  refine ⟨g,?_,fun x _ => valid t _,?_,?_⟩
  · rw [← zero,← zero,e,o]
  · intro x y h k
    obtain ⟨u,rfl⟩ := onto h
    obtain ⟨v,rfl⟩ := onto k
    rw [← addMap,e,e,e,p,addMap]
  intro x y h k eq
  obtain ⟨u,rfl⟩ := onto h
  obtain ⟨v,rfl⟩ := onto k
  rw [e,e] at eq
  exact congrArg (write s) (a u v (injective t eq))

end
end TreeColors.ListGroup
