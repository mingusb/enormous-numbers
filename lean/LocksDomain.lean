import LocksBinder

namespace Locks
open Classical
noncomputable section

universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

variable {A : Type v} {B : Type w} {f : A → Object} {g : B → Object}

theorem domain.fromArc {l : A → Object} (h : made (arc f l) n) : domain f (n+5) := by
  apply answers.raise
  · apply (computes.existsRight h (computes.self id)).change
    intro i
    exact ⟨fun ⟨_,v,r,_⟩ => ⟨v,r⟩,fun ⟨v,r⟩ => ⟨_,v,r,rfl⟩⟩
  omega

theorem domain.find (h : domain f n) (u : computes e x m) :
    answers e (fun i => ∃ t, x i = f t) (max m n+1) :=
  u.branch (answers.pull h x)

theorem domain.product (a : domain f n) (b : domain g m) :
    domain (fun p : A × B => Object.pair (f p.1) (g p.2)) (max n m+2) := by
  obtain ⟨r,u,d⟩ := a
  obtain ⟨s,v,t⟩ := b
  refine ⟨_,((leftRule.seq u).inter (rightRule.seq v)).raise (by omega),?_⟩
  intro i j
  constructor
  · rintro ⟨⟨y,⟨w,h⟩,m⟩,z,⟨k,l⟩,p⟩
    have r := Object.pair.inj (h.symm.trans l)
    obtain ⟨a,x⟩ := (d y j).mp m
    obtain ⟨b,u⟩ := (t z j).mp p
    exact ⟨(a,b),h.trans (congr (congrArg Object.pair x) (r.2.trans u))⟩
  rintro ⟨⟨a,b⟩,rfl⟩
  exact ⟨⟨_,⟨_,rfl⟩,(d _ _).mpr ⟨a,rfl⟩⟩,_,⟨_,rfl⟩,(t _ _).mpr ⟨b,rfl⟩⟩

theorem domain.equiv (a : domain f n) (u : ∀ y, (∃ z, y = f z) ↔ (∃ t, y = g t)) :
    domain g n := answers.change a u

def separates (f : A → Object) := ∀ ⦃i j⦄, f i = f j → i = j

theorem applyArc {a : I → A} {l} (s : separates f) (r : made (arc f l) 0)
    (u : computes e (fun i => f (a i)) n) : computes e (fun i => l (a i)) (n+1) := by
  apply computes.raise
  · apply computes.step u r
    intro i t
    constructor
    · rintro ⟨b,d,q⟩
      exact q.trans (congrArg l (s d).symm)
    exact fun q => ⟨a i,rfl,q⟩
  omega

theorem applyBoth {a : I → A} {b : I → B} {l} (s : separates f) (t : separates g)
    (r : made (both f g l) 0) (u : computes e (fun i => f (a i)) n)
    (v : computes e (fun i => g (b i)) m) :
    computes e (fun i => l (a i) (b i)) (max n m+4) := by
  apply computes.raise
  · apply computes.step (u.join v) r
    intro i w
    constructor
    · rintro ⟨c,d,h,q⟩
      have k := Object.pair.inj h
      have p := s k.1
      have r := t k.2
      subst c d
      exact q
    exact fun q => ⟨a i,b i,rfl,q⟩
  omega

theorem natDomain : domain natural 5 :=
  domain.fromArc (l:=fun i => natural (i+1)) (baseRule (by simp [base,successor]))

theorem pure {x} (h : fixed x ∈ base) (e : I → Object) : computes e (fun _ => x) 0 :=
  ⟨_,baseRule h,fun _ _ => Iff.rfl⟩

end
end Locks
