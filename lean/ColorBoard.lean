import ColorReturn

namespace TreeColors
open Classical
noncomputable section
namespace Partite
open Ramsey

abbrev Links (X : Type) := Nat → Nat → X → X → Prop
abbrev Paint (X : Type) := Nat → Nat → X → X → Nat
abbrev Shape := Nat → Nat → Prop
def Valid {X} (n : Nat) (C : Paint X) := ∀ i j x y, C i j x y < n

def Shows {X} (n k : Nat) (L : List X) (G : Links X) :=
  ∀ C, Valid n C → ∃ f, Increases f ∧ f (demand n 2 f - 1) < k ∧
    ∃ c, ∀ H : Shape, ∃ v : Nat → X, (∀ i, v i ∈ L) ∧
      ∀ a b, a < b → b < demand n 2 f →
        (G (f a) (f b) (v a) (v b) ↔ H a b) ∧
        (H a b → C (f a) (f b) (v a) (v b) = c)

def supports (n t : Nat) :=
  ∃ (k : Nat) (X : Type) (L : List X) (G : Links X),
    L ≠ [] ∧ k * L.length = t ∧ Shows n k L G
def size (n) := minimum (supports n)

end Partite

def fortyEighthEntry := Partite.size fortySeventhEntry

namespace Partite
open Alphabet
variable {X Y : Type}

def Copy (L : List X) (G : Links X) (M : List Y) (F : Links Y) (p : Nat → X → Y) :=
  (∀ i x, x ∈ L → p i x ∈ M) ∧
  ∀ i j, i < j → ∀ x ∈ L, ∀ y ∈ L, F i j (p i x) (p j y) ↔ G i j x y

def pulled (C : Paint Y) (p : Nat → X → Y) : Paint X := fun i j x y => C i j (p i x) (p j y)

def FlatAt (L : List X) (G : Links X) (C : Paint X) (i j c : Nat) :=
  ∀ x ∈ L, ∀ y ∈ L, G i j x y → C i j x y = c

def Lift (n : Nat) (qs : List (Nat × Nat)) (L : List X) (G : Links X) :=
  ∃ (Y : Type) (M : List Y) (F : Links Y), M ≠ [] ∧ ∀ C, Valid n C →
    ∃ p, Copy L G M F p ∧ ∃ D : Nat → Nat → Nat, (∀ i j, D i j < n) ∧
      ∀ i j, (i,j) ∈ qs → FlatAt L G (pulled C p) i j (D i j)

/-- A vertex in either chosen part becomes a word.
Other vertices remember a coordinate where a blank was filled. -/
abbrev Node (X : Type) := List X × Nat

def names (L : List X) (N : Nat) : List (Node X) :=
  (words L (N+1)).flatMap fun w => (List.range (N+1)).map (fun i => (w,i))

def both (R : X → X → Prop) : List X → List X → Prop
  | [],[] => True
  | x::u,y::v => R x y ∧ both R u v
  | _,_ => False

def read (x : Node X) (h : Nat) (z : X) := x.1.getD h (x.1.getD 0 z)

def graph (G : Links X) (r s : Nat) (z : X) : Links (Node X) := fun i j x y =>
  if i = r ∧ j = s then both (G i j) x.1 y.1 else
    G i j (read x y.2 z) (read y x.2 z)

def plant (l : Line) (w : Nat → X) (a : X) :=
  l.map (fun e => (e.map w).getD a)

def embed (r s : Nat) (l : Line) (W : Nat → X × X) (h : Nat) (i : Nat) (a : X) : Node X :=
  if i = r then (plant l (fun k => (W k).1) a,0)
  else if i = s then (plant l (fun k => (W k).2) a,0)
  else ([a],h)

theorem origin {l : Line} {h} (e : l[h]? = some none) (a : X) (w : Nat → X) (z) :
    read (plant l w a,0) h z = a := by
  simp [plant,read,List.getD_eq_getElem?_getD,e]

theorem other (a : X) (i j z) : read ([a],i) j z = a := by
  cases j <;> simp [read]

theorem relation (R : X → X → Prop) (W : Nat → X × X) (x y : X) (l : Line)
    (e : ∀ k, R (W k).1 (W k).2) :
    both R (plant l (fun k => (W k).1) x) (plant l (fun k => (W k).2) y) ↔
    (none ∈ l → R x y) := by
  induction l with
  | nil => simp [plant,both]
  | cons a l ih =>
    unfold plant at *
    cases a with
    | none => simp only [List.map_cons,both,ih,Option.map_none,Option.getD_none];simp;grind
    | some a => simp [both,ih,e]

theorem link {r s i j h : Nat} {l : Line} {G : Links X} {W : Nat → X × X}
    (t : r < s) (f : i < j) (p : l[h]? = some none)
    (e : ∀ k, G r s (W k).1 (W k).2) (z x y : X) :
    graph G r s z i j (embed r s l W h i x) (embed r s l W h j y) ↔ G i j x y := by
  unfold graph
  split
  next a =>
    obtain ⟨rfl,rfl⟩ := a
    have v : none ∈ l := List.mem_iff_getElem?.mpr ⟨_,p⟩
    simp only [embed,ite_true,ite_eq_right (Nat.ne_of_gt t),relation _ _ _ _ _ e,v,true_implies]
  next a =>
    unfold embed
    split <;> split <;> try split <;> try split
    all_goals first | solve | omega | simp only [origin p,other]

theorem grow {l : Line} {L : List X} {w : Nat → X} {a : X}
    (e : ∀ k, w k ∈ L) (f : a ∈ L) :
    plant l w a ∈ words L (l.length+1) := by
  apply wordsMem (by simp [plant])
  intro b t
  obtain ⟨_|k,_,rfl⟩ := List.mem_map.mp t
  · exact f
  exact e k

theorem listed {r s i h} {l : Line} {L : List X} {W : Nat → X × X} {a}
    (p : l[h]? = some none) (e : ∀ k, (W k).1 ∈ L ∧ (W k).2 ∈ L) (f : a ∈ L) :
    embed r s l W h i a ∈ names L l.length := by
  obtain ⟨q,_⟩ := List.getElem?_eq_some_iff.mp p
  unfold embed names
  split
  · exact List.mem_flatMap.mpr ⟨_,grow (fun k => (e k).1) f,
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.succ_pos _),rfl⟩⟩
  split
  · exact List.mem_flatMap.mpr ⟨_,grow (fun k => (e k).2) f,
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.succ_pos _),rfl⟩⟩
  have b : [a] ∈ words L (l.length+1) := wordsMem (by simp) (by simpa)
  exact List.mem_flatMap.mpr ⟨_,b,List.mem_map.mpr ⟨h,List.mem_range.mpr (by omega),rfl⟩⟩

end Partite

end
end TreeColors
