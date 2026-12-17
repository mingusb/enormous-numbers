import LocksDomain
import DistancesPlay
import RooksMem

/-! Compare the relational generators with the observations of
earlier constructions. No previous numbers are evaluated. -/
namespace Locks
open Classical
noncomputable section

universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

open Rooks (Card Check Size)

def key : Card → Object
  | .low t => ground t
  | .mid t => first t
  | .high t => second t
  | .top t => third t
  | .sky a => fourth a

theorem valEq {A : Type u} {x y : A} (h : put x = put y) : x = y :=
  eq_of_heq (Sigma.mk.inj h).2

theorem faithful : separates key := by
  intro a b e
  cases a <;> cases b <;>
    simp only [key,ground,first,second,third,fourth,Object.literal.injEq] at e <;>
    obtain ⟨h,d⟩ := e <;> try contradiction
  · exact congrArg _ (congrArg ULift.down (valEq d))
  · exact congrArg _ (congrArg ULift.down (valEq d))
  · exact congrArg _ (congrArg ULift.down (valEq d))
  · exact congrArg _ (congrArg ULift.down (valEq d))
  exact congrArg _ (valEq d)

theorem natFaithful : separates natural :=
  fun _ _ h => Rooks.inSmall.one (faithful (i:=Rooks.small.dot _) (j:=Rooks.small.dot _) h)

theorem le {a b : I → Nat} (r : computes e (fun i => natural (a i)) n)
    (s : computes e (fun i => natural (b i)) m) :
    answers e (fun i => a i ≤ b i) (max n m+6) := by
  apply answers.raise
  · apply (computes.test (baseRule (show weak ∈ _ from by simp [base])) r s).change
    intro i
    constructor
    · rintro ⟨x,y,a',b',h⟩
      rw [natFaithful a',natFaithful b']
      exact h
    exact fun t => ⟨_,_,rfl,rfl,t⟩
  omega

theorem succ {a : I → Nat} (r : computes e (fun i => natural (a i)) n) :
    computes e (fun i => natural (a i+1)) (n+1) :=
  applyArc natFaithful (l:=fun i => natural (i+1)) (baseRule (by simp [base,successor])) r

structure Zone (s : Size.{u}) : Prop where
  sound : Rooks.Sound s
  ops : ∀ ⦃r⦄, r ∈ rules (fun t => key (s.showAt t)) (fun A => key (s.name A)) → made r 0

theorem zone0 : Zone Rooks.small := by
  refine ⟨Rooks.inSmall,?_⟩
  intro r h
  change r ∈ rules ground (fun A => first (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem zone1 : Zone Rooks.middle := by
  refine ⟨Rooks.inMiddle,?_⟩
  intro r h
  change r ∈ rules first (fun A => second (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem zone2 : Zone Rooks.large := by
  refine ⟨Rooks.inLarge,?_⟩
  intro r h
  change r ∈ rules second (fun A => third (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem zone3 : Zone Rooks.upper := by
  refine ⟨Rooks.inUpper,?_⟩
  intro r h
  change r ∈ rules third fourth at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

variable {s : Size.{u}}

theorem Zone.points (t : Zone s) : separates (fun v => key (s.showAt v)) :=
  fun _ _ d => t.sound.see (faithful d)

theorem Zone.tags (t : Zone s) : separates (fun A => key (s.name A)) :=
  fun _ _ d => t.sound.mark (faithful d)

theorem Zone.objects (t : Zone s) : domain (fun v => key (s.showAt v)) 5 :=
  domain.fromArc (l:=fun v => key (s.name v.1)) (t.ops (by simp [rules]))

theorem Zone.types (t : Zone s) : domain (fun v => key (s.name v)) 5 :=
  domain.fromArc (l:=fun v => key (s.name (List v))) (t.ops (by simp [rules]))

end
end Locks
