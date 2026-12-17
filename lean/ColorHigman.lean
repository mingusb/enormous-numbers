import ColorMinimal

/-! Higman's lemma over any relation that forces an increasing pair. -/
namespace TreeColors
open Classical
noncomputable section

inductive Embeds {A : Type} (R : A → A → Prop) : List A → List A → Prop
  | nil : Embeds R [] []
  | drop {a u v} : Embeds R u v → Embeds R u (a::v)
  | keep {a b u v} : R a b → Embeds R u v → Embeds R (a::u) (b::v)

namespace Embeds
variable {A : Type} {R : A → A → Prop}

theorem empty (w : List A) : Embeds R [] w := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .drop ih

theorem short {u v} (h : Embeds R u v) : u.length ≤ v.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | drop _ ih => exact Nat.le.step ih
  | keep _ _ ih => exact Nat.succ_le_succ ih

def Tail (u v : List A) := ∃ a, v = a :: u

theorem higman (r : Inevitable R) : Inevitable (Embeds R) := by
  apply inevitableMinimal List.length
  intro x b
  have pos (i : Nat) : ∃ a w, x i = a::w := by
    cases e : x i with
    | nil => exact False.elim (b.1 i (i+1) (by omega) (e.symm ▸ empty _))
    | cons a w => exact ⟨a,w,rfl⟩
  have u : Inevitable (fun a c : Under Tail x => Embeds R a.val c.val) := by
    apply childrenGood b
    · rintro _ _ ⟨_,rfl⟩
      exact Nat.lt_succ_self _
    rintro _ _ _ p ⟨_,rfl⟩
    exact .drop p
  let a := fun i => choose (pos i)
  let w := fun i => choose (choose_spec (pos i))
  have e (i) : x i = a i :: w i := choose_spec (choose_spec (pos i))
  obtain ⟨f,inc,ok⟩ := goodPart r a
  obtain ⟨i,j,l,g⟩ := u (fun k => ⟨w (f k),f k,a (f k),e _⟩)
  apply b.1 _ _ (inc l)
  rw [e,e (f j)]
  exact .keep (ok l) g

end Embeds

theorem naturalOrder : Inevitable (fun a b : Nat => a ≤ b) := by
  intro x
  obtain ⟨f,inc,ok⟩ := risingPart x
  exact ⟨_,_,inc (Nat.lt_succ_self 0),ok (Nat.lt_succ_self 0)⟩

/-- All words of length at most k over a finite menu. -/
def words {A : Type} (l : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => [] :: l.flatMap (fun a => (words l k).map (List.cons a))

theorem wordsMem {A : Type} {l v : List A} {k : Nat} (b : v.length ≤ k)
    (h : ∀ i ∈ v, i ∈ l) : v ∈ words l k := by
  induction k generalizing v with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero b)
    simp [words,e]
  | succ k ih =>
    rw [words]
    cases v with
    | nil => exact List.mem_cons_self
    | cons a v =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨a,h _ List.mem_cons_self,List.mem_map.mpr
        ⟨v,ih (Nat.le_of_succ_le_succ b) (fun _ p => h _ (List.mem_cons_of_mem _ p)),rfl⟩⟩

end
end TreeColors
