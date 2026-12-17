import HarmonicsFeedback

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}

/-- All the incoming wires are available at some finite stage. -/
structure Desk (A : Sorts.{u}) [Pass A] where
  stage : Nat
  found : Form A stage

def Desk.with (e : Desk I) (a : Form F n) : Desk (bundle I F) :=
  ⟨_,e.found.pair a⟩

/-- A bound on the number of extra rounds given the incoming port. -/
def Gate (_ : Desk I) {F : Sorts.{v}} [Pass F] (x : ∀ Y, I Y → F Y) (n : Nat) :=
  ∀ ⦃r⦄, Form I r → Fed (I:=I) (F:=F) x (r+n)

variable {e : Desk I}

theorem Gate.grow (p : Gate (F:=F) e x n) (w : n ≤ m) : Gate (F:=F) e x m :=
  fun _ h => (p h).grow (by omega)

theorem Gate.congr {z : ∀ Y, I Y → F Y} (p : Gate (F:=F) e x n)
    (v : ∀ Y i, x Y i = z Y i) : Gate (F:=F) e z n := by
  rw [← funext fun Y => funext (v Y)]
  exact p

theorem Gate.under (p : Gate (F:=F) e x n) (d : Form G m) :
    Gate (F:=F) (e.with d) (fun Y i => x Y i.1) (n+2) :=
  fun _ h => (h.left.link (p h.left.dst)).grow (by omega)

theorem Form.here (d : Form F m) (e : Desk I) :
    Gate (F:=F) (e.with d) (fun _ i => i.2) 1 :=
  fun _ h => h.right

theorem Gate.pair (p : Gate (F:=F) e x n) (q : Gate (F:=G) e y m) :
    Gate (F:=bundle F G) e (fun Y i => (x Y i,y Y i)) (max n m + 1) :=
  fun _ h => ((p h).pair (q h)).grow (by omega)

theorem Gate.first {a : ∀ Y, I Y → F Y × G Y} (p : Gate (F:=bundle F G) e a n) :
    Gate (F:=F) e (fun Y i => (a Y i).1) (n+2) :=
  fun _ h => (p h).first.grow (by omega)

theorem Gate.second {a : ∀ Y, I Y → F Y × G Y} (p : Gate (F:=bundle F G) e a n) :
    Gate (F:=G) e (fun Y i => (a Y i).2) (n+2) :=
  fun _ h => (p h).second.grow (by omega)

theorem Gate.ap {g : ∀ Y, I Y → F Y → G Y} (p : Gate (F:=wires F G) e g n)
    (q : Gate (F:=F) e x m) : Gate (F:=G) e (fun Y i => g Y i (x Y i)) (max n m+2) :=
  fun _ h => ((p h).ap (q h)).grow (by omega)

theorem Gate.link (p : Gate (F:=F) e x n) (q : Fed (I:=F) (F:=G) f m) :
    Gate (F:=G) e (fun Y i => f Y (x Y i)) (max n m + 1) :=
  fun _ h => ((p h).link q).grow (by omega)

theorem Gate.source (e : Desk I) {v : ∀ Y, F Y}
    (s : Fed (I:=fixedAt Unit) (F:=F) (fun Y _ => v Y) m) :
    Gate (F:=F) e (fun Y _ => v Y) (m+2) :=
  fun _ h => (h.const s).grow (by omega)

theorem Form.abstract (d : Form F k) (_ : Form G m)
    {g : ∀ Y, I Y × F Y → G Y} (p : Gate (F:=G) (e.with d) g n) :
    Gate (F:=wires F G) e (fun Y i a => g Y (i,a)) (n+k+2) :=
  fun _ h => (p (h.pair d)).lam.grow (by omega)

theorem Form.solve {g : ∀ Y, I Y × F Y → Prop} {a : ∀ Y, I Y → F Y}
    (d : Form F k) (p : Gate (F:=Flag) (e.with d) g n)
    (e' : ∀ Y i y, g Y (i,y) ↔ a Y i = y) :
    Gate (F:=F) e a (n+k+2) :=
  fun _ h => (d.solves (p (h.pair d)) e').grow (by omega)

end
end Harmonics
