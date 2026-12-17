import DistancesPattern
import RooksPieces

/-! Relate two observations of the same rank. If the two initial
observations agree, any new row on one side has a matching row
on the other side at the preceding rank. -/
namespace Distances
open Classical
noncomputable section

open Rooks (Card Check Size)
universe u
variable {m h : Nat} {a b : Table} {x y z w : Card}

def pigment : Card → Ink
  | .low p => ink0 p
  | .mid p => ink1 p
  | .high p => ink2 p
  | .top p => ink3 p
  | .sky A => ink4 (bundle A)

theorem packed {A : Type u} {x y : A} (d : bundle x = bundle y) : x = y :=
  eq_of_heq (Sigma.mk.inj d).2

theorem unmixed {x y} (u : pigment x = pigment y) : x = y := by
  cases x <;> cases y <;> have k := congrArg Prod.fst u <;>
    simp only [pigment,ink0,ink1,ink2,ink3,ink4] at k <;> try contradiction
  · exact congrArg _ (packed (packed (packed (packed (Prod.mk.inj u).2))))
  · exact congrArg _ (packed (packed (packed (Prod.mk.inj u).2)))
  · exact congrArg _ (packed (packed (Prod.mk.inj u).2))
  · exact congrArg _ (packed (Prod.mk.inj u).2)
  exact congrArg _ (packed (Prod.mk.inj u).2)

def marked (f : Row → Card) := (fun r => pigment (f r)) ∈ columns

def twin (m h : Nat) (a b : Table) := impression m a h = impression m b h

theorem twin.rev (u : twin m h a b) : twin m h b a := Eq.symm u

theorem twin.more (u : twin m (h+1) a b) (r : Row) :
    ∃ s, twin (m+1) h (extend a r) (extend b s) := by
  have v := congrFun (show (fun t => ∃ z, impression (m+1) (extend a z) h = t) =
    (fun t => ∃ z, impression (m+1) (extend b z) h = t) from u)
    (impression (m+1) (extend a r) h)
  have l := (Iff.of_eq v).mp ⟨r,rfl⟩
  obtain ⟨s,t⟩ := l
  exact ⟨s,t.symm⟩

def shared (m : Nat) (a b : Table) (x y : Card) :=
  ∃ i, i < m ∧ ∃ f, marked f ∧ f (a i) = x ∧ f (b i) = y

theorem shared.rev (t : shared m a b x y) : shared m b a y x := by
  obtain ⟨i,z,f,p,c,d⟩ := t
  exact ⟨i,z,f,p,d,c⟩

theorem shared.more (t : shared m a b x y) {r s} : shared (m+1) (extend a r) (extend b s) x y := by
  obtain ⟨i,z,f,p,c,d⟩ := t
  exact ⟨i+1,Nat.succ_lt_succ z,f,p,c,d⟩

theorem shared.new {f} (u : marked f) {r s} :
    shared (m+1) (extend a r) (extend b s) (f r) (f s) :=
  ⟨0,Nat.succ_pos _,f,u,rfl,rfl⟩

theorem twin.agree (t : twin m h a b) (u : shared m a b x y)
    (v : shared m a b x z) : y = z := by
  induction h generalizing m a b with
  | zero =>
    obtain ⟨i,e,g,r,rfl,rfl⟩ := u
    obtain ⟨j,d,f,q,l,rfl⟩ := v
    let p : Pair := ((i,fun a => pigment (g a)),(j,fun a => pigment (f a)))
    have h : matrix m a p := ⟨⟨e,r⟩,⟨d,q⟩,congrArg pigment l.symm⟩
    rw [show matrix m a = matrix m b from t] at h
    exact unmixed h.2.2
  | succ h ih =>
    obtain ⟨s,l⟩ := t.more (origin 0)
    exact ih l u.more v.more

end
end Distances
