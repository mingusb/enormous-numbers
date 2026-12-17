import KineticWires

namespace Kinetic
open Classical
noncomputable section

def has (s x : Signal) : Prop :=
  ∃ (I : Type 1) (g : I → Signal), s = bank g ∧ ∃ i, g i = x

theorem inBank {I : Type 1} (f : I → Signal) (x) : has (bank f) x ↔ ∃ i, f i = x := by
  constructor
  · rintro ⟨J,g,e,j,rfl⟩
    exact (bankEq.mp e).2 j
  exact fun a => ⟨_,f,rfl,a⟩

def port (P : Signal → Prop) : Signal :=
  if h : ∃ (I : Type 1) (f : I → Signal), ∀ s, P s ↔ ∃ i, f i = s then
    bank (choose (choose_spec h)) else digit 0

theorem portOn {I : Type 1} {P : Signal → Prop} {f : I → Signal}
    (a : ∀ s, P s ↔ ∃ i, f i = s) : port P = bank f := by
  have z : ∃ (J : Type 1) (g : J → Signal), ∀ s, P s ↔ ∃ j, g j = s :=
    ⟨I,f,a⟩
  rw [port,dite_eq_left z,bankEq]
  have q := choose_spec (choose_spec z)
  constructor
  · intro i
    obtain ⟨j,u⟩ := (a _).mp ((q _).mpr ⟨i,rfl⟩)
    exact ⟨j,u.symm⟩
  intro i
  exact (q _).mp ((a _).mpr ⟨i,rfl⟩)

theorem portHas {I : Type 1} {P : Signal → Prop} {f : I → Signal}
    (a : ∀ s, P s ↔ ∃ i, f i = s) (s : Signal) : has (port P) s ↔ P s := by
  rw [portOn a, inBank,a]

def takeOne (P : Signal → Prop) : Signal :=
  if h : ∃ s, P s ∧ ∀ t, P t → s = t then choose h else digit 0

theorem unique {P : Signal → Prop} {v : Signal}
    (a : ∀ x, P x ↔ v = x) : takeOne P = v := by
  have h : ∃ s, P s ∧ ∀ t, P t → s = t :=
    ⟨v,(a v).mpr rfl,fun t => (a t).mp⟩
  rw [takeOne,dite_eq_left h]
  exact (choose_spec h).2 _ ((a v).mpr rfl)

def left (w : Signal) := takeOne fun x => ∃ y, w = pair x y
def right (w : Signal) := takeOne fun y => ∃ x, w = pair x y
def look (s x : Signal) := takeOne fun y => has s (pair x y)
def value (s : Signal) := if h : ∃ n, digit n = s then choose h else 0

theorem leftPair (x y) : left (pair x y) = x :=
  unique fun _ => ⟨fun ⟨_,t⟩ => (pairEq.mp t).1,fun t => ⟨y, pairEq.mpr ⟨t,rfl⟩⟩⟩
theorem rightPair (x y) : right (pair x y) = y :=
  unique fun _ => ⟨fun ⟨_,t⟩ => (pairEq.mp t).2,fun t => ⟨x,pairEq.mpr ⟨rfl,t⟩⟩⟩
theorem valueDigit (n) : value (digit n) = n := by
  have t : ∃ m, digit m = digit n := ⟨n,rfl⟩
  rw [value,dite_eq_left t]
  exact digitEq.mp (choose_spec t)

def flag (p : Prop) : Signal := if p then digit 1 else digit 0
def on (s : Signal) : Prop := s = digit 1
theorem onFlag (p) : on (flag p) ↔ p := by
  unfold on flag
  split
  · simp [*]
  simp [digitEq, *]
theorem flagEq {p q} : flag p = flag q ↔ p = q := by
  constructor
  · intro h
    exact propext (by rw [← onFlag p,h,onFlag])
  exact fun h => h ▸ rfl

def tensor (f : Signal → Signal) (s : Signal) :=
  port (fun w => ∃ x, has s x ∧ pair x (f x) = w)

theorem tensorBank {I : Type 1} (f : Signal → Signal) (a : I → Signal) :
    tensor f (bank a) = bank (fun i => pair (a i) (f (a i))) := by
  apply portOn
  intro s
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨i,rfl⟩ := (inBank a x).mp h
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨a i,(inBank a _).mpr ⟨i,rfl⟩,rfl⟩

theorem readTensor {s x : Signal} (h : has s x) (f : Signal → Signal) :
    look (tensor f s) x = f x := by
  obtain ⟨I,g,rfl,i,rfl⟩ := h
  apply unique
  intro y
  rw [tensorBank,inBank]
  constructor
  · rintro ⟨j,e⟩
    have a := pairEq.mp e
    rw [← a.1]
    exact a.2
  exact fun e => ⟨i,pairEq.mpr ⟨rfl,e⟩⟩

end
end Kinetic
