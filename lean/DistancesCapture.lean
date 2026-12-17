import DistancesLink

namespace Distances
open Classical
noncomputable section

open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}

def captured (p : Check) :=
  ∀ ⦃m h a b x y z x' y' z'⦄, twin m (h+1) a b → shared m a b x x' →
    shared m a b y y' → shared m a b z z' → p x y z → p x' y' z'

theorem captured.both (k : captured p) (w : twin m (h+1) a b)
    (l : shared m a b x x') (r : shared m a b y y') (d : shared m a b z z') :
    p x y z ↔ p x' y' z' := ⟨k w l r d,k w.rev l.rev r.rev d.rev⟩

theorem graph {f g u} (t : marked f) (s : marked g) (v : marked u)
    (e : ∀ x y z, p x y z ↔ ∃ r, x = f r ∧ y = g r ∧ z = u r) : captured p := by
  intro m h a b x y z x' y' z' q l r d w
  obtain ⟨i,rfl,rfl,rfl⟩ := (e x y z).mp w
  obtain ⟨j,k⟩ := q.more i
  exact (e _ _ _).mpr ⟨j,k.agree l.more (shared.new t),k.agree r.more (shared.new s),
    k.agree d.more (shared.new v)⟩

theorem edge {f g} (t : marked f) (s : marked g)
    (e : ∀ x y z, p x y z ↔ ∃ r, x = f r ∧ y = g r) : captured p := by
  intro m h a b x y z x' y' z' q l r d w
  obtain ⟨i,rfl,rfl⟩ := (e x y z).mp w
  obtain ⟨j,k⟩ := q.more i
  exact (e _ _ _).mpr ⟨j,k.agree l.more (shared.new t),k.agree r.more (shared.new s)⟩

theorem fixed {v} (t : marked (fun _ => v)) : captured (Rooks.fixedCard v) := by
  intro m h a b x y z x' y' z' q l r d w
  obtain ⟨j,k⟩ := q.more (origin 0)
  rw [show x = v from w] at l
  exact k.agree l.more (shared.new t)

theorem standard {f} (u : (fun r => pigment (f r)) ∈ standards) : marked f := by
  unfold marked
  simp only [columns,List.mem_append,u,true_or]

theorem natural : marked (fun r => Rooks.small.dot r.index) := by
  apply standard
  change (fun r : Row => ink0 (bundle r.index)) ∈ _
  simp [standards]

theorem core {p} (u : p ∈ Rooks.pieces) : captured p := by
  simp [Rooks.pieces] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro m h a b x y z x' y' z' q l r d w
    rw [show x = y from w] at l
    exact q.agree l r
  · refine edge natural (g:=fun i => Rooks.small.dot (i.index+1)) ?_ ?_
    · apply standard
      change (fun r : Row => ink0 (bundle r.index.succ)) ∈ _
      simp [standards]
    intro x y z
    exact ⟨fun ⟨n,a,b⟩ => ⟨origin n,a,b⟩,fun ⟨r,a,b⟩ => ⟨r.index,a,b⟩⟩
  all_goals
    refine fixed ?_
    apply standard
    simp [standards,pigment,Rooks.Size.dot,Rooks.small,bundle]

end
end Distances
