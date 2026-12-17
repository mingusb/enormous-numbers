import LocksTests

namespace Locks
open Classical
noncomputable section

open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

variable {s : Size.{u}} {t : Size.{max u v}}

def application (s : Size.{u}) : Rel := fun x y =>
  ∃ (v : Val.{u}) (A : Type u) (f : v.1 → A),
    x = .pair (key (s.dot f)) (.pair (key (s.showAt v)) (key (s.name A))) ∧
    y = key (s.dot (f v.2))

def attachList (s : Size.{u}) : Rel := fun x y =>
  ∃ (v : Val.{u}) (l : List v.1),
    x = .pair (key (s.showAt v)) (key (s.dot l)) ∧ y = key (s.dot (v.2::l))

theorem Zone.call (h : Zone s) : made (application s) 0 :=
  h.ops (by unfold application; simp [rules,Rooks.Size.dot])

theorem Zone.insert (h : Zone s) : made (attachList s) 0 :=
  h.ops (by unfold attachList; simp [rules,Rooks.Size.dot])

theorem Zone.listed (h : Zone s) : expresses (Rooks.insertAt s) := by
  refine joint h.insert ?_
  intro x y z
  constructor
  · rintro ⟨v,l,u,w⟩
    obtain ⟨a,b⟩ := Object.pair.inj u
    exact ⟨v,faithful a,l,faithful b,faithful w⟩
  rintro ⟨v,rfl,l,rfl,rfl⟩
  exact ⟨v,l,rfl,rfl⟩

theorem Zone.applied (h : Zone s) : expresses (Rooks.evaluate s) := by
  intro I e n x y z f g t
  let label := fun A => key (s.name A)
  have b := (f.shift label).join ((g.shift label).join (current e label))
  have p := computes.test h.call b (t.shift label)
  apply ((domain.some (P:=fun i A => application s
    (.pair (key (x i)) (.pair (key (y i)) (label A))) (key (z i))) h.types p).raise
    (by omega)).change
  intro i
  constructor
  · rintro ⟨_,v,A,l,d,w⟩
    obtain ⟨a,c⟩ := Object.pair.inj d
    exact ⟨v,put (l v.2),faithful (Object.pair.inj c).1,faithful w,l,faithful a,rfl⟩
  rintro ⟨v,w,a,b,l,d,r⟩
  refine ⟨w.1,v,w.1,l,?_,?_⟩
  · rw [a,d]
  rw [b,r]

theorem Zone.checks (h : Zone s) {p} (u : p ∈ Rooks.tests s) : expresses p := by
  simp [Rooks.tests] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaArc s.showAt (fun v => s.name v.1) (h.ops (by simp [rules])) (fun _ _ _ => Iff.rfl)
  · exact viaBoth s.name s.name (fun A B => s.name (A × B))
      (h.ops (by simp [rules])) (fun _ _ _ => Iff.rfl)
  · exact viaBoth s.showAt s.showAt (fun v w => s.dot (v.2,w.2))
      (h.ops (by simp [rules,Rooks.Size.dot])) (fun _ _ _ => Iff.rfl)
  · exact viaBoth s.name s.name (fun A B => s.name (A → B))
      (h.ops (by simp [rules])) (fun _ _ _ => Iff.rfl)
  · exact h.applied
  · exact viaArc s.name (fun A => s.name (List A))
      (h.ops (by simp [rules])) (fun _ _ _ => Iff.rfl)
  · exact viaArc s.name (fun A => s.dot ([] : List A))
      (h.ops (by simp [rules,Rooks.Size.dot])) (fun _ _ _ => Iff.rfl)
  exact h.listed

end
end Locks
