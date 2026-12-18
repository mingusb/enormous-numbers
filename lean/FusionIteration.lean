import FusionChains

namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

def AtStep (s : Lab I) (a : I → Nat → Dot) (k : Nat) :=
  ∃ p ∈ cloud medium s.left s.right k,
    ∀ i j, p (a i j :: natural j :: s.feed i) = a i (j+1)

theorem loop {a : I → Nat → Dot} {x : I → Nat}
    (f : Seen s (fun i => a i 0) n) (step : AtStep s a k) (q : Hit s x m) :
    Seen s (fun i => a i (x i)) (max (max n m+1) k+1) := by
  obtain ⟨w,r,d⟩ := f.join q in0_2
  obtain ⟨p,t,b⟩ := step
  refine ⟨_,collides in3_0 r t,?_⟩
  intro i
  rw [cycle,d]
  change ifPoint (Ground Nat) (.point (ULift.up (x i))) _ = _
  rw [ifHere]
  change repeatAt (fun j v => p (v :: natural j :: s.feed i)) (a i 0) (x i) = _
  suffices h : ∀ l, repeatAt (fun j v => p (v :: natural j :: s.feed i)) (a i 0) l = a i l from h _
  intro l
  induction l with
  | zero => rfl
  | succ l ih => rw [repeatAt,ih,b]

theorem Hit.bySteps {x : I → Nat} {v : I → A} {t : (I × Nat) × A → A}
    (q : Hit s x m) (y : Hit s v n)
    (g : Hit (push (push s Nat) A) t k)
    (f : I → Nat → A) (base : ∀ i, f i 0 = v i)
    (step : ∀ i j, f i (j+1) = t ((i,j), f i j)) :
    Hit s (fun i => f i (x i)) (max (max n m+1) k+1) := by
  refine loop (a:=fun i j => jar (f i j)) (y.eqn (fun i => (base i).symm)) ?_ q
  obtain ⟨p,h,b⟩ := g
  refine ⟨p,h,fun i j => ?_⟩
  dsimp only
  rw [step]
  exact b ((i,j),f i j)

theorem Hit.advance {x : I → Nat} (q : Hit s x m) :
    Hit s (fun i => x i+1) (max 2 m+1) :=
  ((supplied in0_9).use s).ap q Domain.num

theorem number (n : Nat) : Source n (2*n+1) := by
  induction n with
  | zero => exact supplied in0_8
  | succ n ih =>
    intro a b
    exact (ih a b).advance.weaken (by omega)

theorem Hit.iterate {x : I → Nat} {v : I → A} {t : I → Nat → A → A}
    (q : Hit s x m) (y : Hit s v n)
    (g : Hit s t k) (z : Domain A j)
    (f : I → Nat → A) (base : ∀ i, f i 0 = v i)
    (step : ∀ i r, f i (r+1) = t i r (f i r)) :
    Hit s (fun i => f i (x i)) (k+j+n+m+10) := by
  have v₀ := (g.under Nat).ap (here s Nat) (z.fn z)
  have v₁ := (v₀.under A).ap (here (push s Nat) A) z
  exact (q.bySteps y v₁ f base step).weaken (by omega)

theorem Domain.recursion (h : Domain A k) {f : Nat → A} {v : A} {g : Nat → A → A}
    (a : Source v m) (b : Source g n) (base : f 0 = v) (step : ∀ j, f (j+1) = g j (f j)) :
    Source f (n+k+m+15) := by
  intro u v'
  let s := openLab u v'
  have r := (here s Nat).iterate (a.use _) (b.use _) h (fun _ => f)
    (fun _ => base) (fun _ => step)
  exact (Domain.num.lam h r).weaken (by omega)

end
end Fusion
