import ColorDeadlines

namespace TreeColors
open Classical
noncomputable section
namespace Pairs

structure Group (A : Type) where
  zero : A
  plus : A → A → A
  neg : A → A
  unit : ∀ a, plus a zero = a
  cancel : ∀ a, plus a (neg a) = zero
  comm : ∀ a b, plus a b = plus b a
  assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  twice : ∀ a b, plus a a = plus b b → a = b
  halves : ∀ a, ∃ b, plus b b = a
  live : ∃ a, a ≠ zero

structure Flip {A} (G : Group A) where
  act : A → A
  invol : ∀ a, act (act a) = a
  linear : ∀ a b, act (G.plus a b) = G.plus (act a) (act b)

def commute {A} {G : Group A} (X Z : Flip G) :=
  ∀ a, X.act (Z.act a) = Z.act (X.act a)

structure System {A} (G : Group A) (d : Nat) where
  x : Fin d → Flip G
  z : Fin d → Flip G
  cross : ∀ i a, (z i).act ((x i).act a) = G.neg ((x i).act ((z i).act a))
  xx : ∀ i j, commute (x i) (x j)
  zz : ∀ i j, commute (z i) (z j)
  zx : ∀ i j, i ≠ j → commute (z i) (x j)

def lists {A : Type} (l : List A) := l.Nodup ∧ ∀ x, x ∈ l
def possible (d m : Nat) := ∃ (A : Type) (G : Group A) (_ : System G d)
    (l : List A), lists l ∧ l.length = m
def least (d) := minimum (possible d)
def amount (n) := least (Signals.time n)
end Pairs

def sixtySixthEntry := Pairs.amount sixtyFifthEntry

namespace Pairs
variable {A : Type} (G : Group A)

theorem left (a b c : A) (h : G.plus a b = G.plus a c) : b = c := by
  have w (x) : G.plus (G.plus a x) (G.neg a) = x := by
    rw [G.comm a x,G.assoc,G.cancel,G.unit]
  exact (w b).symm.trans ((congrArg (fun y => G.plus y (G.neg a)) h).trans (w c))

theorem unique (a b : A) (h : G.plus a b = G.zero) : G.neg a = b :=
  left G a _ _ ((G.cancel a).trans h.symm)

theorem inverse (a) : G.neg (G.neg a) = a := unique G _ _ ((G.comm ..).trans (G.cancel a))

theorem mix (a b c d : A) : G.plus (G.plus a b) (G.plus c d) =
    G.plus (G.plus a c) (G.plus b d) := by
  rw [G.assoc,← G.assoc b,G.comm b c,G.assoc c,G.assoc]

theorem distributes (a b) : G.neg (G.plus a b) = G.plus (G.neg a) (G.neg b) := by
  apply unique
  rw [mix,G.cancel,G.cancel,G.unit]

variable {G} (F : Flip G)
theorem neutral : F.act G.zero = G.zero := by
  apply left G (F.act G.zero)
  rw [← F.linear,G.unit,G.unit]

theorem negates (a) : F.act (G.neg a) = G.neg (F.act a) := by
  symm
  apply unique
  rw [← F.linear,G.cancel,neutral]

theorem noFixed {a} (h : G.neg a = a) : a = G.zero :=
  G.twice _ _ (by have t := G.cancel a;rw [h] at t;rw [G.unit,t])

structure Link {A} (G : Group A) where
  x : Flip G
  z : Flip G
  sign : ∀ a, z.act (x.act a) = G.neg (x.act (z.act a))

namespace Link
variable (p : Link G)

abbrev Fix := {a // p.z.act a = a}

def combine (v : p.Fix × p.Fix) := G.plus v.1.val (p.x.act v.2.val)

theorem cancelFirst (v : p.Fix × p.Fix) :
    G.plus (p.combine v) (p.z.act (p.combine v)) = G.plus v.1.val v.1.val := by
  rw [combine,p.z.linear,p.sign,v.1.property,v.2.property,mix,G.cancel,G.unit]

theorem inject (v w : p.Fix × p.Fix) (h : p.combine v = p.combine w) : v = w := by
  have a : v.1.val = w.1.val :=
    G.twice _ _ (by rw [← p.cancelFirst,← p.cancelFirst,h])
  unfold combine at h
  rw [a] at h
  have b := congrArg p.x.act (left G _ _ _ h)
  rw [p.x.invol,p.x.invol] at b
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)

theorem onto (a : A) : ∃ v, p.combine v = a := by
  obtain ⟨b,rfl⟩ := G.halves a
  have h : p.z.act (G.plus b (p.z.act b)) = G.plus b (p.z.act b) := by
    rw [p.z.linear,p.z.invol,G.comm]
  let c := G.plus b (G.neg (p.z.act b))
  have q : p.z.act c = G.neg c := by
    unfold c
    rw [p.z.linear,negates,p.z.invol,distributes,inverse,G.comm]
  have w : p.z.act (p.x.act c) = p.x.act c := by
    rw [p.sign,q,negates,inverse]
  refine ⟨(⟨_,h⟩,⟨_,w⟩),?_⟩
  change G.plus (G.plus b (p.z.act b)) (p.x.act (p.x.act c)) = _
  rw [p.x.invol]
  unfold c
  rw [mix,G.cancel,G.unit]

def fixed : Group p.Fix where
  zero := ⟨_,neutral p.z⟩
  plus a b := ⟨G.plus a.val b.val,by rw [p.z.linear,a.property,b.property]⟩
  neg a := ⟨G.neg a.val,by rw [negates,a.property]⟩
  unit a := Subtype.ext (G.unit a.val)
  cancel a := Subtype.ext (G.cancel a.val)
  comm a b := Subtype.ext (G.comm a.val b.val)
  assoc a b c := Subtype.ext (G.assoc a.val b.val c.val)
  twice a b e := Subtype.ext (G.twice _ _ (congrArg Subtype.val e))
  halves a := by
    obtain ⟨b,e⟩ := G.halves a.val
    have t := G.twice (p.z.act b) b (by rw [← p.z.linear,e,a.property])
    exact ⟨⟨b,t⟩,Subtype.ext e⟩
  live := by
    obtain ⟨a,h⟩ := G.live
    obtain ⟨v,rfl⟩ := p.onto a
    by_cases d : v.1.val = G.zero
    · refine ⟨v.2,fun e => h ?_⟩
      have f : v.2.val = G.zero := congrArg Subtype.val e
      rw [combine,d,f,neutral,G.unit]
    exact ⟨v.1,fun e => d (congrArg Subtype.val e)⟩

def restrict (T : Flip G) (h : commute p.z T) : Flip p.fixed where
  act a := ⟨T.act a.val,by rw [h,a.property]⟩
  invol a := Subtype.ext (T.invol a.val)
  linear a b := Subtype.ext (T.linear a.val b.val)
end Link

variable {d : Nat} (S : System G (d+1))
def pair := Link.mk (S.x 0) (S.z 0) (S.cross 0)

def remaining : System (pair S).fixed d where
  x i := (pair S).restrict (S.x i.succ) (S.zx 0 i.succ (Ne.symm (Fin.succ_ne_zero i)))
  z i := (pair S).restrict (S.z i.succ) (S.zz 0 i.succ)
  cross i a := Subtype.ext (S.cross i.succ a.val)
  xx i j a := Subtype.ext (S.xx i.succ j.succ a.val)
  zz i j a := Subtype.ext (S.zz i.succ j.succ a.val)
  zx i j h a := Subtype.ext (S.zx i.succ j.succ (by simpa using h) a.val)

end Pairs

end
end TreeColors
