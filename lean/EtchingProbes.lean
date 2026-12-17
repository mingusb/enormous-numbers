import EtchingFold

/-! Transfer the probes of the lamp construction to any presentation.
Every use of a packet is extensional, including a request for a set which
would be too large to be a bank. -/
namespace Etching
open Classical Census Kinetic
noncomputable section

variable {M : Type 2}

namespace Frame

def contains (s : Frame M) (x y : M) := ∃ P, narrow P ∧ x = s.set P ∧ P y

def singleOr {A : Type u} (z : A) (P : A → Prop) :=
  if h : ∃ x, P x ∧ ∀ y, P y → x = y then choose h else z

def select (s : Frame M) (P : M → Prop) := singleOr (s.dig 0) P
def count (s : Frame M) (x : M) := singleOr 0 (fun n => s.dig n = x)

def fst (s : Frame M) (w : M) := s.select fun x => ∃ y, w = s.join x y
def snd (s : Frame M) (w : M) := s.select fun y => ∃ x, w = s.join x y
def read (s : Frame M) (w x : M) := s.select fun y => s.contains w (s.join x y)
def bundle (s : Frame M) (x : M) :=
  s.set fun y => ∃ a : Element, s.tag a.1 = x ∧ s.elt a = y
def nats (s : Frame M) := s.set fun x => ∃ n, s.dig n = x
def small (s : Frame M) := s.set fun x => ∃ A, s.tag A = x

end Frame

namespace Fits
variable {s : Frame M} (a : Fits s)
include a

theorem sameIn {x y} : showIn s x = showIn s y ↔ x = y := (bijective a).1 _ _
theorem pre (y : M) : ∃ x, showIn s x = y := (bijective a).2 _
theorem numeral (n) : showIn s (digit n) = s.dig n := display a _
theorem label (A) : showIn s (tag A) = s.tag A := display a _
theorem item (A) (x : A) : showIn s (token A x) = s.elt ⟨A,x⟩ := display a _
theorem joined (x y) :
    showIn s (pair x y) = s.join (showIn s x) (showIn s y) := display a _

theorem every {p : Signal → Prop} {q : M → Prop} (t : ∀ x, p x ↔ q (showIn s x)) :
    (∀ x, p x) ↔ ∀ y, q y := by
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := a.pre y
    exact (t x).mp (h x)
  exact fun h x => (t x).mpr (h _)

theorem some {p : Signal → Prop} {q : M → Prop} (t : ∀ x, p x ↔ q (showIn s x)) :
    (∃ x, p x) ↔ ∃ y, q y := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(t x).mp h⟩
  rintro ⟨y,h⟩
  obtain ⟨x,rfl⟩ := a.pre y
  exact ⟨x,(t x).mpr h⟩

theorem portMap {P : Signal → Prop} {Q : M → Prop} (h : ∀ x, P x ↔ Q (showIn s x)) :
    showIn s (port P) = s.set Q := by
  by_cases b : narrow P
  · obtain ⟨I,f,r⟩ := (rangeCriterion (digit 0) P).mp b
    rw [portOn r,bank,display a,fold]
    apply congrArg s.set
    funext y
    obtain ⟨x,rfl⟩ := a.pre y
    apply propext
    change (∃ i, showIn s (f i) = showIn s x) ↔ _
    simp only [a.sameIn,← h,r]
  have u : ¬ narrow Q := by
    intro t
    obtain ⟨I,f,r⟩ := (rangeCriterion (s.dig 0) Q).mp t
    have v (i) := a.pre (f i)
    apply b
    apply (rangeCriterion (digit 0) P).mpr
    refine ⟨I,fun i => choose (v i),?_⟩
    intro x
    rw [h,r]
    exact exists_congr fun i => by rw [← a.sameIn (x:=choose (v i)),show showIn s (choose (v i)) = f i from choose_spec (v i)]
  rw [port,dite_eq_right (fun q => b ((rangeCriterion (digit 0) _).mpr q)),a.numeral]
  exact (a.2.1.2.2.2.2.2 Q u).symm

theorem inside (x y) : has x y ↔ s.contains (showIn s x) (showIn s y) := by
  constructor
  · rintro ⟨I,f,rfl,j,rfl⟩
    refine ⟨_, image (s.dig 0) (fun i => showIn s (f i)),?_,j,rfl⟩
    rw [bank,display a]
    rfl
  rintro ⟨P,w,h,yin⟩
  obtain ⟨I,f,r⟩ := (rangeCriterion (s.dig 0) P).mp w
  have v (i) := a.pre (f i)
  let g := fun i => choose (v i)
  have z (i) : showIn s (g i) = f i := choose_spec (v i)
  have k : x = bank g := by
    apply a.sameIn.mp
    rw [h,bank,display a,fold]
    apply congrArg s.set
    funext t
    apply propext
    change P t ↔ ∃ i, showIn s (g i) = t
    simp only [z,r]
  obtain ⟨i,e⟩ := (r _).mp yin
  exact ⟨I,g,k,i,a.sameIn.mp ((z i).trans e)⟩

end Fits

end
end Etching
