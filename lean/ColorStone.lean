import ColorTiling

/-! Word ultrafilters. The compactness argument uses the free
ultrafilter extension already proved for natural numbers. -/
namespace TreeColors
open Classical
noncomputable section
namespace Stone
open Maximal Alphabet

abbrev Test := Family Word
abbrev Point := Family Test

def andP (p q : Test) : Test := fun x => p x ∧ q x
def neg (p : Test) : Test := fun x => ¬p x
def allOf (l : List Test) : Test := fun x => ∀ p ∈ l, p x
def jointly (F : Point) := ∀ l : List Test, (∀ p ∈ l, F p) → ∃ x, allOf l x
structure Pure (U : Point) : Prop where
  some : ∀ {p}, U p → ∃ x, p x
  up : ∀ {p q}, U p → Sub p q → U q
  meet : ∀ {p q}, U p → U q → U (andP p q)
  either : ∀ p, U p ∨ U (neg p)

def code (w : Word) (k : Nat) := Alphabet.pair k (encode w)
def word (i : Nat) :=
  if h : ∃ w, ∃ k, code w k = i then choose h else []

theorem unpack (w : Word) (k : Nat) : word (code w k) = w := by
  have h : ∃ v, ∃ m, code v m = code w k := ⟨_,_,rfl⟩
  rw [word,dite_eq_left h]
  obtain ⟨_,e⟩ := choose_spec h
  exact inj (pairInj e).2

def accepts (F U : Point) := Pure U ∧ Sub F U

theorem extend {F : Point} (j : jointly F) : ∃ U, accepts F U := by
  let P := fun r : Blocks.SetN => ∃ p, F p ∧ r = p ∘ word
  have h : Blocks.Joint P := by
    intro l a n
    have cover : ∃ s : List Test, (∀ p ∈ s, F p) ∧ ∀ i, allOf s (word i) → Blocks.Hit l i := by
      induction l with
      | nil => exact ⟨[],by simp,by simp [Blocks.Hit]⟩
      | cons r l ih =>
        obtain ⟨p,u,rfl⟩ := a _ List.mem_cons_self
        obtain ⟨s,e,b⟩ := ih (fun _ t => a _ (List.mem_cons_of_mem _ t))
        refine ⟨p::s,List.forall_mem_cons.mpr ⟨u,e⟩,?_⟩
        intro i m q t
        rcases List.mem_cons.mp t with rfl|v
        · exact m _ List.mem_cons_self
        exact b i (fun _ t => m _ (List.mem_cons_of_mem _ t)) q v
    obtain ⟨s,a,b⟩ := cover
    obtain ⟨x,e⟩ := j s a
    exact ⟨code x n,by unfold code Alphabet.pair;omega,b _ (by rw [unpack];exact e)⟩
  obtain ⟨U,u,g⟩ := Blocks.extend h
  refine ⟨fun p => U (p ∘ word),⟨?_,?_,?_,?_⟩,fun p f => g ⟨p,f,rfl⟩⟩
  · intro p e
    obtain ⟨i,_,q⟩ := u.wide _ e 0
    exact ⟨word i,q⟩
  · exact fun {_ _} b t => u.up b (fun _ y => t y)
  · exact fun {_ _} b t => u.meet b t
  exact fun p => u.either (p ∘ word)

variable {U V W F : Point} {p q : Test}

theorem Pure.clean (u : Pure U) (a : U p) (b : U (neg p)) : False := by
  obtain ⟨_,v,w⟩ := u.some (u.meet a b)
  exact w v

theorem Pure.compl (u : Pure U) (b : ¬U p) : U (neg p) := (u.either p).resolve_left b

theorem Pure.all (u : Pure U) (b : ∀ x, p x) : U p := by
  apply Classical.byContradiction
  intro e
  obtain ⟨x,c⟩ := u.some (u.compl e)
  exact c (b x)

theorem Pure.inter (u : Pure U) {l} (e : ∀ p ∈ l, U p) : U (allOf l) := by
  induction l with
  | nil => exact u.all (by simp [allOf])
  | cons p l ih =>
    have b := ih (fun _ t => e _ (List.mem_cons_of_mem _ t))
    apply u.up (u.meet (e _ List.mem_cons_self) b)
    exact fun _ a => List.forall_mem_cons.mpr ⟨a.1,a.2⟩

theorem Pure.eq (u : Pure U) (v : Pure V) (e : Sub U V) : U = V := by
  apply antisym e
  exact fun p v' => Classical.byContradiction (fun b => v.clean v' (e (u.compl b)))

def prod (U V : Point) : Point := fun p => U (fun x => V (fun y => p (x++y)))

theorem Pure.prod (u : Pure U) (v : Pure V) : Pure (Stone.prod U V) := by
  constructor
  · intro p e
    obtain ⟨x,t⟩ := u.some e
    obtain ⟨y,h⟩ := v.some t
    exact ⟨_,h⟩
  · exact fun {_ _} a b => u.up a (fun _ t => v.up t (fun _ h => b h))
  · exact fun {_ _} a b => u.up (u.meet a b) (fun _ t => v.meet t.1 t.2)
  intro p
  rcases u.either (fun x => V (fun y => p (x++y))) with e|e
  · exact .inl e
  exact .inr (u.up e (fun _ t => v.compl t))

theorem assoc (U V W : Point) : prod (prod U V) W = prod U (prod V W) := by
  funext p
  unfold prod
  simp only [List.append_assoc]

def point (x : Word) : Point := fun p => p x
theorem atWord (x) : Pure (point x) :=
  ⟨fun {_} h => ⟨_,h⟩,fun {_ _} a e => e a,fun {_ _} a b => ⟨a,b⟩, fun p => em (p x)⟩

end Stone

end
end TreeColors
