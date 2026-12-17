import ColorStacks

namespace TreeColors
open Classical
noncomputable section
namespace Stacks
open Stone Alphabet

structure Node (k : Nat) where
  val : Point
  stay : Stay k val
  idem : prod val val = val
  left : prod (fold fall val) val = val
  right : prod val (fold fall val) = val

def zero : Node 0 :=
  ⟨point [],⟨atWord _,fun _ => ⟨.nil,rfl⟩⟩,rfl,rfl,rfl⟩

theorem next {k} (u : Node k) : ∃ v : Node (k+1), fold fall v.val = u.val := by
  let P := u.val
  let S : Region := fun Q => Stay (k+1) Q ∧ fold fall Q = P
  have a : Compact S := by
    refine ⟨lifted u.stay,fun {_} h => h.1.1,?_⟩
    intro Q h
    refine ⟨⟨h.1,fun t => h.2 (fun _ b => b.1.2 t)⟩,?_⟩
    apply Eq.symm
    apply u.stay.1.eq (imagePure h.1 fall)
    intro p b
    apply h.2
    intro V v
    change fold fall V p
    rw [v.2]
    exact b
  let R := translate S P
  have y {U} (e : R U) : S U ∧ prod U P = U := by
    obtain ⟨V,v,rfl⟩ := e
    refine ⟨⟨?_,?_⟩,by rw [assoc,u.idem]⟩
    · simpa using product v.1 u.stay
    rw [downMul,v.2]
    exact u.right
  have m : ∀ {U V}, R U → R V → R (prod U V) := by
    intro U V r t
    have g := (y r).1
    have b := (y t).1
    refine ⟨prod U V,⟨?_,?_⟩,by rw [assoc,(y t).2]⟩
    · simpa using product g.1 b.1
    rw [downMul,g.2,b.2]
    exact u.idem
  obtain ⟨Q,q,i⟩ := idempotent (a.translate u.stay.1) m
  obtain ⟨⟨f,b⟩,v⟩ := y q
  have w : Stay (k+1) (prod P Q) := by simpa using product u.stay f
  have s : fold fall (prod P Q) = P := by rw [downMul,b];exact u.left
  have r : prod (prod P Q) P = prod P Q := by rw [assoc,v]
  refine ⟨⟨prod P Q,w,?_,?_,?_⟩,s⟩
  · rw [← assoc (prod P Q),r,assoc,i]
  · rw [s,← assoc];exact congrArg (fun x => prod x Q) u.idem
  rw [s,r]

def node : (k : Nat) → Node k
  | 0 => zero
  | k+1 => choose (next (node k))

def U (k) := (node k).val

theorem step (k) : fold fall (U (k+1)) = U k := choose_spec (next (node k))

theorem stays (k) : Stay k (U k) := (node k).stay

theorem adjacent (k) : prod (U k) (U (k+1)) = U (k+1) ∧
    prod (U (k+1)) (U k) = U (k+1) := by
  rw [← step k]
  exact ⟨(node _).left,(node _).right⟩

theorem absorb {i k} (a : i ≤ k) :
    prod (U i) (U k) = U k ∧ prod (U k) (U i) = U k := by
  induction a with
  | refl => exact ⟨(node _).idem,(node _).idem⟩
  | @step k _ ih =>
    constructor
    · calc
        _ = prod (U i) (prod (U k) (U (k+1))) := by rw [(adjacent k).1]
        _ = _ := by rw [← assoc,ih.1,(adjacent k).1]
    calc
      _ = prod (prod (U (k+1)) (U k)) (U i) := by rw [(adjacent k).2]
      _ = _ := by rw [assoc,ih.2,(adjacent k).2]

theorem rule (i j) : prod (U i) (U j) = U (max i j) := by
  rcases Nat.le_total i j with a|a
  · rw [Nat.max_eq_right a,(absorb a).1]
  rw [Nat.max_eq_left a,(absorb a).2]

end Stacks

end
end TreeColors
