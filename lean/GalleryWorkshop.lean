import GalleryBest
import GalleryMasks

namespace Galleries
open Classical
noncomputable section

universe u v
variable {X : Type u} {l : List (Plot X)} {m n : Nat} {p q : Plot X}

theorem art.atom (a : p ∈ l) : art l 0 p := mask.base a

theorem art.pad (h : art l m p) (e : m ≤ n) : art l n p := by
  induction e with
  | refl => exact h
  | step _ a => exact mask.base (Or.inl a)

theorem art.all (l : List (Plot X)) (n : Nat) : art l n (fun _ _ => True) := by
  obtain ⟨_,e⟩ := maskAt l n
  rw [e]
  exact .full

theorem art.take (a : art l n p) (b : art l n q) : art l n (meet p q) := by
  obtain ⟨_,e⟩ := maskAt l n
  rw [e] at a b ⊢
  exact .stack a b

theorem art.reflect (a : art l n p) : art l n (turn p) := by
  obtain ⟨_,e⟩ := maskAt l n
  rw [e] at a ⊢
  exact .flip a

theorem art.neg (a : art l n p) : art l n (negative p) := by
  obtain ⟨_,e⟩ := maskAt l n
  rw [e] at a ⊢
  exact .invert a

theorem art.via (a : art l n p) (b : art l n q) : art l (n+1) (join p q) :=
  mask.base (Or.inr ⟨p,q,a,b,rfl⟩)

theorem art.sameAs (a : art l n p) (b : ∀ x y, p x y ↔ q x y) : art l n q := by
  have e : p = q := funext fun x => funext fun y => propext (b x y)
  exact e ▸ a

theorem art.every {Y : Type v} (s : List Y) (f : Y → Plot X)
    (h : ∀ i ∈ s, art l n (f i)) :
    art l n (fun x y => ∀ i ∈ s, f i x y) := by
  induction s with
  | nil => exact (art.all _ _).sameAs fun _ _ => by simp
  | cons i s u =>
    apply ((h i List.mem_cons_self).take (u (fun j v => h _ (List.mem_cons_of_mem _ v)))).sameAs
    simp [meet]

theorem art.only (a : art l n Eq) (b : art l n p) : art l (n+1) (face (fun x => p x x)) := by
  apply ((a.take b).via (art.all _ _)).sameAs
  simp [join,meet,face]

end
end Galleries
