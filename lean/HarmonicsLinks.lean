import HarmonicsAdapt

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}

def Form (A : Sorts.{v}) [Pass A] := available (jack A)

def box (f : ∀ Y, I Y → F Y) : Box :=
  ⟨jack I,jack F,fun Y u => code F Y (f Y (raw I Y u))⟩

def Fed (x : ∀ Y, I Y → F Y) (n : Nat) :=
  stocked (box (I:=I) (F:=F) x) n

theorem Form.grow (u : Form F n) (h : n ≤ m) : Form F m := available.grow u h
theorem Form.pair (u : Form F n) (v : Form G m) : Form (bundle F G) (max n m+1) :=
  available.product u v
theorem Form.map (u : Form F n) (v : Form G m) : Form (wires F G) (max n m+1) :=
  available.arrow u v
theorem Form.list (u : Form F n) : Form (buses F) (n+1) := available.list u

theorem Fed.src (s : Fed (I:=I) (F:=F) x n) : Form I n := stocked.left s
theorem Fed.dst (s : Fed (I:=I) (F:=F) x n) : Form F n := stocked.right s
theorem Fed.grow (s : Fed (I:=I) (F:=F) x n) (h : n ≤ m) :
    Fed (I:=I) (F:=F) x m := stocked.grow s h

theorem Fed.link (s : Fed (I:=I) (F:=F) x n) (t : Fed (I:=F) (F:=G) f m) :
    Fed (I:=I) (F:=G) (fun Y i => f Y (x Y i)) (max n m+1) := by
  unfold Fed box at *
  have h := stockSeq s t
  simp only [raw,code,Pass.back] at h
  exact h

theorem Fed.pair (s : Fed (I:=I) (F:=F) x n) (t : Fed (I:=I) (F:=G) y m) :
    Fed (I:=I) (F:=bundle F G) (fun Y i => (x Y i,y Y i)) (max n m+1) :=
  stockPair s t

theorem Form.self (s : Form F n) :
    Fed (I:=F) (F:=F) (fun _ v => v) (n+1) := by
  unfold Fed box
  simp only [raw,code,Pass.forth]
  exact available.equip s (b:=direct (jack F)) (by simp)

theorem Form.erase (s : Form F n) :
    Fed (I:=F) (F:=fixedAt Unit) (fun _ _ => ()) (n+1) :=
  available.equip s (b:=Harmonics.erase (jack F)) (by simp)

theorem Form.fst (s : Form F n) (t : Form G m) :
    Fed (I:=bundle F G) (F:=F) (fun _ v => v.1) (max n m+1) := by
  have z := available.both s t (b:=first (jack F) (jack G)) (by simp)
  change stocked ⟨tensor (jack F) (jack G),jack F,fun Y v => code F Y (raw F Y v.1)⟩ _
  simp only [raw,code,Pass.forth]
  exact z

theorem Form.last (t : Form G m) (s : Form F n) :
    Fed (I:=bundle F G) (F:=G) (fun _ v => v.2) (max n m+1) := by
  have z := available.both s t (b:=second (jack F) (jack G)) (by simp)
  change stocked ⟨tensor (jack F) (jack G),jack G,fun Y v => code G Y (raw G Y v.2)⟩ _
  simp only [raw,code,Pass.forth]
  exact z

theorem Fed.under (s : Fed (I:=I) (F:=F) x n) (t : Form G m) :
    Fed (I:=bundle I G) (F:=F) (fun Y v => x Y v.1) (max (max n m+1) n+1) :=
  (s.src.fst t).link s

theorem Form.const (u : Form I n) {v : ∀ Y, F Y}
    (s : Fed (I:=fixedAt Unit) (F:=F) (fun Y _ => v Y) m) :
    Fed (I:=I) (F:=F) (fun Y _ => v Y) (max (n+1) m+1) :=
  u.erase.link s

end
end Harmonics
