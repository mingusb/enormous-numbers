import TreeIndexed
namespace TreeTape.Equivalence
open TreeExistence TreeTape.Ops Classical
open SetCoding (N)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

variable {n i j : ℕ} {d : Mem} {t s : T}

def Represents.index (a : Represents n d i t) (x : Z) :=
  if h : x ∈ t.v then choose (a.shape.all x h) else 0
theorem Represents.spec (a : Represents n d i t) {x : Z} (hx : x ∈ t.v) :
    a.index x < dim d i ∧ a.name (a.index x) = x := by
  rw [index,dite_eq_left hx]
  exact choose_spec (a.shape.all x hx)
theorem Represents.back (a : Represents n d i t) {k : ℕ} (hk : k < dim d i) :
    a.index (a.name k) = k :=
  a.shape.inj (a.spec (a.shape.ent _ hk)).1 hk (a.spec (a.shape.ent _ hk)).2

theorem Represents.swap (a : Represents n d i t) {u v : ℕ}
    (hu : u < dim d i) (hv : v < dim d i) :
    joint (dad n d i) u v = joint (dad n d i) v u :=
  a.shape.inj (joint_bound _ hu hv) (joint_bound _ hv hu)
    (onlyMeet (a.shape.ent _ (joint_bound _ hu hv)) (a.shape.ent _ (joint_bound _ hv hu))
      (a.shape.infimum hu hv) (flipMeet (a.shape.infimum hv hu)))

theorem mapIff (a : Represents n d i t) (b : Represents n d j s) :
    HasMap n d i j ↔ Emb t s := by
  constructor
  · rintro ⟨g,fit,test⟩
    have good (k : ℕ) (hk : k < dim d i) : g k < dim d j :=
      Nat.lt_succ_of_le (fit k (Nat.zero_le _) hk)
    let f := fun x => b.name (g (a.index x))
    have hf (k : ℕ) (hk : k < dim d i) : f (a.name k) = b.name (g k) := by
      dsimp [f]
      rw [a.back hk]
    refine ⟨f,?_,?_,?_,?_⟩
    · intro x hx
      exact b.shape.ent _ (good _ (a.spec hx).1)
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := a.shape.all _ hx
      rw [hf u hu,b.col _ (good u hu),a.col u hu]
      exact congrArg tint (test u hu).1.symm
    · intro x hx y hy e
      obtain ⟨u,hu,rfl⟩ := a.shape.all _ hx
      obtain ⟨v,hv,rfl⟩ := a.shape.all _ hy
      rw [hf u hu,hf v hv] at e
      have eq := b.shape.inj (good u hu) (good v hv) e
      rcases lt_trichotomy u v with l|rfl|l
      · exact (( (test v hv).2 u l).1 eq).elim
      · rfl
      · exact (( (test u hu).2 v l).1 eq.symm).elim
    · intro x hx y hy z hz m
      obtain ⟨u,hu,rfl⟩ := a.shape.all _ hx
      obtain ⟨v,hv,rfl⟩ := a.shape.all _ hy
      have hz' := joint_bound (dad n d i) hu hv
      have ez := onlyMeet hz (a.shape.ent _ hz') m (a.shape.infimum hu hv)
      rw [ez,hf _ hz',hf u hu,hf v hv]
      have eq : g (joint (dad n d i) u v) = joint (dad n d j) (g u) (g v) := by
        rcases lt_trichotomy u v with l|rfl|l
        · rw [a.swap hu hv,b.swap (good u hu) (good v hv)]
          exact ((test v hv).2 u l).2
        · rw [joint_eq,joint_eq]
        · exact ((test u hu).2 v l).2
      rw [eq]
      exact b.shape.infimum (good u hu) (good v hv)
  · rintro ⟨f,ent,col,inj,meet⟩
    let g := fun k => b.index (f (a.name k))
    have spec (k : ℕ) (hk : k < dim d i) :
        g k < dim d j ∧ b.name (g k) = f (a.name k) := b.spec (ent _ (a.shape.ent _ hk))
    refine ⟨g,fun k _ hk => Nat.le_of_lt_succ (spec k hk).1,?_⟩
    intro u hu
    constructor
    · apply tint_inj (a.bound _ hu) (b.bound _ (spec u hu).1)
      rw [← a.col u hu,← b.col _ (spec u hu).1,(spec u hu).2,col _ (a.shape.ent _ hu)]
    · intro v vu
      have hv := vu.trans hu
      have hz := joint_bound (dad n d i) hu hv
      have gu := (spec u hu).1
      have gv := (spec v hv).1
      constructor
      · intro eq
        have e := (spec v hv).2.symm.trans ((congrArg b.name eq).trans (spec u hu).2)
        exact (Nat.ne_of_lt vu) (a.shape.inj hv hu (inj _ (a.shape.ent _ hv) _ (a.shape.ent _ hu) e))
      · apply b.shape.inj (spec _ hz).1 (joint_bound _ gu gv)
        apply onlyMeet (b.shape.ent _ (spec _ hz).1) (b.shape.ent _ (joint_bound _ gu gv))
          _ (b.shape.infimum gu gv)
        rw [(spec u hu).2,(spec v hv).2,(spec _ hz).2]
        exact meet _ (a.shape.ent _ hu) _ (a.shape.ent _ hv) _ (a.shape.ent _ hz)
          (a.shape.infimum hu hv)

#print axioms mapIff
end
end TreeTape.Equivalence
